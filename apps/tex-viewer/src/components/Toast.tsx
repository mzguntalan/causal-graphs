export type ToastMessage = { readonly id: number; readonly kind: "info" | "success" | "error"; readonly text: string };

const Toast = ({ toast }: { readonly toast: ToastMessage | null }) =>
  toast ? <div key={toast.id} className={`toast toast-${toast.kind}`}>{toast.text}</div> : null;

export default Toast;
