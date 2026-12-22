/** Small stroke icons (16px, currentColor). */
type IconProps = { readonly size?: number };

const Svg = ({ size = 16, children }: IconProps & { readonly children: React.ReactNode }) => (
  <svg width={size} height={size} viewBox="0 0 16 16" fill="none" stroke="currentColor"
       strokeWidth={1.6} strokeLinecap="round" strokeLinejoin="round" aria-hidden="true">
    {children}
  </svg>
);

/** Down arrow above a line. */
export const DownloadIcon = (p: IconProps) => (
  <Svg {...p}><path d="M8 2v8M4.5 6.5 8 10l3.5-3.5M3 13.5h10" /></Svg>
);

/** Printer. */
export const PrintIcon = (p: IconProps) => (
  <Svg {...p}>
    <path d="M4.5 6V2.5h7V6" />
    <rect x="2" y="6" width="12" height="5.5" rx="1" />
    <path d="M4.5 9.5h7v4h-7z" />
  </Svg>
);

/** Circular arrow (refresh). */
export const RefreshIcon = (p: IconProps) => (
  <Svg {...p}><path d="M13 8a5 5 0 1 1-1.6-3.7M13 2.5v3h-3" /></Svg>
);

/** Triangle (export). */
export const ExportIcon = (p: IconProps) => (
  <Svg {...p}><path d="M8 2.5 14 13H2z" /></Svg>
);
