import { defineConfig } from "vite";
import react from "@vitejs/plugin-react";

const address = { host: "0.0.0.0", port: 5174, strictPort: true, allowedHosts: true } as const;

export default defineConfig({ plugins: [react()], server: address, preview: address });
