// The icon of an outside link under a proof's title, chosen by its label or its address.
const line = (d) => `<svg viewBox="0 0 18 18" width="18" height="18" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.25" stroke-linecap="round" stroke-linejoin="round"><path d="${d}"/></svg>`;

const KINDS = [
  [/^hexagon|\/\/(www\.)?hexagonmath\.org\//i, 'M9 2.25 14.85 5.6v6.8L9 15.75 3.15 12.4V5.6z'],
  [/^lean\b/i, 'M6.25 5 2.5 9l3.75 4M11.75 5l3.75 4-3.75 4'],
  [/^source files /i, 'M2.5 4.5c0-.55.45-1 1-1h3.25l1.75 2h6c.55 0 1 .45 1 1v7c0 .55-.45 1-1 1h-11c-.55 0-1-.45-1-1z'],
  [/arxiv/i, 'M10.5 2.25H5c-.55 0-1 .45-1 1v11.5c0 .55.45 1 1 1h8c.55 0 1-.45 1-1v-9zM10.5 2.25v3.5H14M6.75 9.25h4.5M6.75 12.25h4.5'],
];
const ANY = 'M7.5 10.5a3 3 0 0 0 4.5.3l2-2a3 3 0 0 0-4.25-4.25l-1.1 1.1M10.5 7.5a3 3 0 0 0-4.5-.3l-2 2a3 3 0 0 0 4.25 4.25l1.1-1.1';

export const linkIcon = (label, url) => line(KINDS.find(([k]) => k.test(`${label} ${url}`))?.[1] || ANY);
