/** Open the browser's print dialog for a PDF by loading it in a hidden same-origin iframe. */
export const printPdf = (url: string): void => {
  const frame = document.createElement("iframe");
  Object.assign(frame.style, { position: "fixed", width: "0", height: "0", border: "0", right: "0", bottom: "0" });
  frame.src = url;
  frame.onload = () => {
    frame.contentWindow?.focus();
    frame.contentWindow?.print();
    // Keep the frame alive while the dialog is open; remove it on the next focus of the page.
    window.addEventListener("focus", () => setTimeout(() => frame.remove(), 1000), { once: true });
  };
  document.body.appendChild(frame);
};
