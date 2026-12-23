import { useEffect, useState } from "react";

export type Route = { readonly kind: "gallery" } | { readonly kind: "example"; readonly slug: string };

export const routePath = (route: Route): string => {
  switch (route.kind) {
    case "gallery":
      return "/";
    case "example":
      return `/example/${route.slug}`;
  }
};

const parseRoute = (path: string): Route => {
  const slug = /^\/example\/([\w-]+)\/?$/.exec(path)?.[1];
  return slug ? { kind: "example", slug } : { kind: "gallery" };
};

export const useRoute = (): readonly [Route, (route: Route) => void] => {
  const [route, setRoute] = useState<Route>(() => parseRoute(location.pathname));
  useEffect(() => {
    const follow = (): void => setRoute(parseRoute(location.pathname));
    addEventListener("popstate", follow);
    return () => removeEventListener("popstate", follow);
  }, []);
  const go = (next: Route): void => {
    history.pushState(null, "", routePath(next));
    setRoute(next);
  };
  return [route, go];
};
