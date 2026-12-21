import type { Request, Response } from "express";
import type { SessionEvent, SessionStatus } from "../shared/types.ts";

/** Single-active-client session registry, pushed to clients over SSE. */
const makeSessions = () => {
  const clients = new Map<string, Response>();
  let active: string | null = null;

  const send = (id: string, res: Response): void => {
    const event: SessionEvent = { status: (id === active ? "active" : "inactive") satisfies SessionStatus };
    res.write(`data: ${JSON.stringify(event)}\n\n`);
  };
  const broadcast = (): void => clients.forEach((res, id) => send(id, res));

  const connect = (req: Request, res: Response): void => {
    const id = String(req.query.id ?? "");
    if (!id) { res.status(400).end(); return; }
    res.writeHead(200, { "Content-Type": "text/event-stream", "Cache-Control": "no-store", Connection: "keep-alive" });
    clients.get(id)?.end();
    clients.set(id, res);
    if (active === null || !clients.has(active)) active = id;
    broadcast();
    const ping = setInterval(() => res.write(": ping\n\n"), 25_000);
    req.on("close", () => {
      clearInterval(ping);
      if (clients.get(id) === res) clients.delete(id);
      if (active === id && !clients.has(id)) active = null;
    });
  };

  const claim = (id: string): void => {
    active = id;
    broadcast();
  };

  return { connect, claim };
};

export default makeSessions;
