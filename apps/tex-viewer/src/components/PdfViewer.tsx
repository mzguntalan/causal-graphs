import * as pdfjs from "pdfjs-dist";
import workerUrl from "pdfjs-dist/build/pdf.worker.min.mjs?url";
import { useEffect, useRef, useState } from "react";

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

const renderPage = async (page: pdfjs.PDFPageProxy, scale: number): Promise<HTMLCanvasElement> => {
  const dpr = window.devicePixelRatio || 1;
  const vp = page.getViewport({ scale: scale * dpr });
  const canvas = document.createElement("canvas");
  canvas.width = vp.width;
  canvas.height = vp.height;
  canvas.style.width = `${vp.width / dpr}px`;
  canvas.style.height = `${vp.height / dpr}px`;
  await page.render({ canvas, canvasContext: canvas.getContext("2d")!, viewport: vp }).promise;
  return canvas;
};

type Props = { readonly url: string };

const PdfViewer = ({ url }: Props) => {
  const scroller = useRef<HTMLDivElement>(null);
  const pagesEl = useRef<HTMLDivElement>(null);
  const [doc, setDoc] = useState<pdfjs.PDFDocumentProxy | null>(null);
  const [zoom, setZoom] = useState<Zoom>({ kind: "fit-width" });
  const [scale, setScale] = useState(1);
  const [error, setError] = useState<string | null>(null);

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
      const top = el.scrollTop;
      const first = await doc.getPage(1);
      const s = resolveScale(zoom, first, { width: el.clientWidth, height: el.clientHeight });
      const pages = await Promise.all(Array.from({ length: doc.numPages }, (_, i) => doc.getPage(i + 1)));
      const canvases = await Promise.all(pages.map((p) => renderPage(p, s)));
      if (cancelled || !pagesEl.current) return;
      pagesEl.current.replaceChildren(...canvases);
      el.scrollTop = top;
      setScale(s);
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
      </div>
      <div className="pdf-scroll" ref={scroller}>
        {error ? <div className="muted pad">No PDF yet — compile first.</div> : <div className="pdf-pages" ref={pagesEl} />}
      </div>
    </div>
  );
};

export default PdfViewer;
