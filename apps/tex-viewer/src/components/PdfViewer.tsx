import * as pdfjs from "pdfjs-dist";
import workerUrl from "pdfjs-dist/build/pdf.worker.min.mjs?url";
import { useEffect, useRef, useState } from "react";
import { DownloadIcon, ExportIcon, PrintIcon } from "./Icons.tsx";
import { printPdf } from "../lib/print.ts";
import type { PdfBox, PdfLocation } from "../../shared/types.ts";

pdfjs.GlobalWorkerOptions.workerSrc = workerUrl;

export type Zoom =
  | { readonly kind: "scale"; readonly value: number }
  | { readonly kind: "fit-page" }
  | { readonly kind: "fit-width" };

const ZOOM_STEP = 1.2;
const PAGE_GAP = 16;

const resolveScale = (zoom: Zoom, page: pdfjs.PDFPageProxy, box: { width: number; height: number }): number => {
  const vp = page.getViewport({ scale: 1 });
  switch (zoom.kind) {
    case "scale": return zoom.value;
    case "fit-width": return (box.width - 2 * PAGE_GAP) / vp.width;
    case "fit-page": return Math.min((box.width - 2 * PAGE_GAP) / vp.width, (box.height - 2 * PAGE_GAP) / vp.height);
  }
};

type Dest = string | readonly unknown[];

/** A clickable region on a page, in CSS pixels relative to the page. */
type LinkTarget =
  | { readonly kind: "internal"; readonly dest: Dest }
  | { readonly kind: "external"; readonly url: string };
type PageLink = { readonly rect: readonly [number, number, number, number]; readonly target: LinkTarget };

type LinkAnnotation = { subtype: string; rect: number[]; dest?: Dest | null; url?: string };

const toLink = (a: LinkAnnotation, vp: pdfjs.PageViewport): PageLink | null => {
  if (a.subtype !== "Link") return null;
  const target: LinkTarget | null = a.url ? { kind: "external", url: a.url } : a.dest ? { kind: "internal", dest: a.dest } : null;
  if (!target) return null;
  const [rx1 = 0, ry1 = 0, rx2 = 0, ry2 = 0] = a.rect;
  const [x1, y1] = vp.convertToViewportPoint(rx1, ry1) as [number, number];
  const [x2, y2] = vp.convertToViewportPoint(rx2, ry2) as [number, number];
  return { rect: [Math.min(x1, x2), Math.min(y1, y2), Math.abs(x2 - x1), Math.abs(y2 - y1)], target };
};

type Navigate = (target: LinkTarget) => void;

const renderPage = async (page: pdfjs.PDFPageProxy, scale: number, navigate: Navigate): Promise<HTMLDivElement> => {
  const dpr = window.devicePixelRatio || 1;
  const cssVp = page.getViewport({ scale });
  const vp = page.getViewport({ scale: scale * dpr });
  const wrapper = document.createElement("div");
  wrapper.className = "pdf-page";
  wrapper.style.width = `${cssVp.width}px`;
  wrapper.style.height = `${cssVp.height}px`;
  const canvas = document.createElement("canvas");
  canvas.width = vp.width;
  canvas.height = vp.height;
  canvas.style.width = `${cssVp.width}px`;
  canvas.style.height = `${cssVp.height}px`;
  await page.render({ canvas, canvasContext: canvas.getContext("2d")!, viewport: vp }).promise;
  const links = ((await page.getAnnotations()) as LinkAnnotation[]).flatMap((a) => toLink(a, cssVp) ?? []);
  const anchors = links.map(({ rect: [x, y, w, h], target }) => {
    const el = document.createElement("a");
    el.className = "pdf-link";
    Object.assign(el.style, { left: `${x}px`, top: `${y}px`, width: `${w}px`, height: `${h}px` });
    el.onclick = (e) => { e.preventDefault(); navigate(target); };
    if (target.kind === "external") el.href = target.url;
    return el;
  });
  wrapper.replaceChildren(canvas, ...anchors);
  return wrapper;
};

/** Resolve a destination to (page index, top offset within the page in CSS px). */
const resolveDest = async (doc: pdfjs.PDFDocumentProxy, dest: Dest, scale: number): Promise<{ page: number; top: number } | null> => {
  const explicit = typeof dest === "string" ? await doc.getDestination(dest) : dest;
  if (!explicit || explicit.length === 0) return null;
  const ref = explicit[0];
  const page = typeof ref === "number" ? ref : await doc.getPageIndex(ref as Parameters<typeof doc.getPageIndex>[0]);
  const vp = (await doc.getPage(page + 1)).getViewport({ scale });
  const mode = (explicit[1] as { name?: string } | undefined)?.name;
  const y = mode === "XYZ" ? (explicit[3] as number | null) : mode === "FitH" || mode === "FitBH" ? (explicit[2] as number | null) : null;
  const top = y == null ? 0 : vp.convertToViewportPoint(0, y)[1] ?? 0;
  return { page, top };
};

/** A box to flash in the viewer; `nonce` re-triggers the same box. */
export type PdfHighlight = PdfBox & { readonly nonce: number; readonly flash: boolean };

type Props = {
  readonly url: string;
  readonly highlight: PdfHighlight | null;
  /** Copy the compiled PDF to the repository root. */
  readonly onExport: () => void;
  readonly onDoubleClick: (loc: PdfLocation) => void;
};

const HIGHLIGHT_MS = 1600;

const PdfViewer = ({ url, highlight, onDoubleClick, onExport }: Props) => {
  const scroller = useRef<HTMLDivElement>(null);
  const pagesEl = useRef<HTMLDivElement>(null);
  const [doc, setDoc] = useState<pdfjs.PDFDocumentProxy | null>(null);
  const [zoom, setZoom] = useState<Zoom>({ kind: "fit-width" });
  const [scale, setScale] = useState(1);
  const [error, setError] = useState<string | null>(null);
  const scaleRef = useRef(1);
  scaleRef.current = scale;

  const handleDoubleClick = (e: React.MouseEvent<HTMLDivElement>) => {
    const pageEl = (e.target as HTMLElement).closest(".pdf-page");
    if (!(pageEl instanceof HTMLElement) || !pagesEl.current) return;
    const page = Array.prototype.indexOf.call(pagesEl.current.children, pageEl) + 1;
    const r = pageEl.getBoundingClientRect();
    const s = scaleRef.current;
    onDoubleClick({ page, x: (e.clientX - r.left) / s, y: (e.clientY - r.top) / s });
  };

  /** Scroll to (and optionally flash) a highlight; false if pages are not rendered yet. */
  const applyHighlight = (h: PdfHighlight, smooth: boolean): boolean => {
    const pageEl = pagesEl.current?.children[h.page - 1];
    const el = scroller.current;
    if (!(pageEl instanceof HTMLElement) || !el) return false;
    const s = scaleRef.current;
    el.scrollTo({ top: pageEl.offsetTop + h.y * s - el.clientHeight / 3, behavior: smooth ? "smooth" : "auto" });
    if (h.flash) {
      const box = document.createElement("div");
      box.className = "pdf-highlight";
      Object.assign(box.style, {
        left: `${h.x * s - 2}px`, top: `${h.y * s - 2}px`,
        width: `${h.width * s + 4}px`, height: `${h.height * s + 4}px`,
      });
      pageEl.appendChild(box);
      setTimeout(() => box.remove(), HIGHLIGHT_MS);
    }
    return true;
  };
  const pending = useRef<PdfHighlight | null>(null);

  useEffect(() => {
    if (highlight) pending.current = applyHighlight(highlight, true) ? null : highlight;
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [highlight]);

  useEffect(() => {
    const task = pdfjs.getDocument({ url });
    task.promise.then((d) => { setDoc(d); setError(null); }, (e: unknown) => setError(String(e)));
    return () => void task.destroy();
  }, [url]);

  useEffect(() => {
    const el = scroller.current;
    if (!doc || !el) return;
    let cancelled = false;
    const draw = async () => {
      const first = await doc.getPage(1);
      const s = resolveScale(zoom, first, { width: el.clientWidth, height: el.clientHeight });
      const pages = await Promise.all(Array.from({ length: doc.numPages }, (_, i) => doc.getPage(i + 1)));
      const navigate: Navigate = (target) => {
        if (target.kind === "external") { window.open(target.url, "_blank", "noopener"); return; }
        void resolveDest(doc, target.dest, s).then((loc) => {
          const pageEl = loc && pagesEl.current?.children[loc.page];
          if (loc && pageEl instanceof HTMLElement) el.scrollTo({ top: pageEl.offsetTop + loc.top - 8, behavior: "smooth" });
        });
      };
      const rendered = await Promise.all(pages.map((p) => renderPage(p, s, navigate)));
      if (cancelled || !pagesEl.current) return;
      // Read the position now, not when the draw started: draws overlap (mount + ResizeObserver),
      // and an earlier one may have scrolled to a pending highlight in the meantime.
      const top = el.scrollTop;
      pagesEl.current.replaceChildren(...rendered);
      el.scrollTop = top;
      scaleRef.current = s;
      setScale(s);
      if (pending.current && applyHighlight(pending.current, false)) pending.current = null;
    };
    void draw();
    const ro = new ResizeObserver(() => zoom.kind !== "scale" && void draw());
    ro.observe(el);
    return () => { cancelled = true; ro.disconnect(); };
  }, [doc, zoom]);

  return (
    <div className="pdf">
      <div className="pdf-toolbar">
        <button onClick={() => setZoom({ kind: "scale", value: scale / ZOOM_STEP })}>−</button>
        <span className="pdf-scale">{Math.round(scale * 100)}%</span>
        <button onClick={() => setZoom({ kind: "scale", value: scale * ZOOM_STEP })}>+</button>
        <button className={zoom.kind === "fit-page" ? "active" : ""} onClick={() => setZoom({ kind: "fit-page" })}>Fit page</button>
        <button className={zoom.kind === "fit-width" ? "active" : ""} onClick={() => setZoom({ kind: "fit-width" })}>Fit width</button>
        <span className="pdf-toolbar-spacer" />
        <button className="icon-button" onClick={onExport} title="Export" aria-label="Export"><ExportIcon /></button>
        <a className="icon-button" href={url} download="main.pdf" title="Download PDF" aria-label="Download PDF"><DownloadIcon /></a>
        <button className="icon-button" onClick={() => printPdf(url)} title="Print" aria-label="Print"><PrintIcon /></button>
      </div>
      <div className="pdf-scroll" ref={scroller}>
        {error ? <div className="muted pad">No PDF yet — compile first.</div> : <div className="pdf-pages" ref={pagesEl} onDoubleClick={handleDoubleClick} />}
      </div>
    </div>
  );
};

export default PdfViewer;
