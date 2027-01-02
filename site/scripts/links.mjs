// The date and the outside links under a proof's title. site/proofs.json gives `published` (2027-01-01) and `links` ({label: url}).
import { linkIcon } from './icons.mjs';
import { esc } from '../src/markup.js';

const DAY = /^\d{4}-\d\d-\d\d$/;
const shown = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', year: 'numeric', month: 'short', day: 'numeric' });
const ids = (p) => (p.combines ? p.sections.map((s) => s.of) : [p.id]);

// The date of a proof, or the earliest among the proofs of a combined entry.
export function date(p, all = {}) {
  const d = ids(p).map((id) => all[id]).filter((t) => DAY.test(t) && !isNaN(Date.parse(t))).sort()[0];
  return d ? `<time class="date" datetime="${d}">${shown.format(new Date(d))}</time>` : '';
}

// Every outside link of a proof, each address once. A label that several sections of a combined entry share takes their numbers.
export function links(p, { links: all = {}, files = {} }) {
  const paper = p.checks?.paper;
  const got = ids(p).flatMap((id, i) => Object.entries({ ...(paper && { Hexagon: paper.url }), ...all[id] }).map(([label, url]) => ({ label, url, n: i + 1 })));
  if (paper) got.push({ label: 'Lean proof', url: paper.lean, title: 'Lean proof cited by the paper' });
  if (files[p.id]) got.push({ label: 'Source files', url: files[p.id] });
  const kept = got.filter((l, i) => /^https?:\/\//.test(l.url) && got.findIndex((o) => o.url === l.url) === i);
  const twin = (l) => l.n && kept.some((o) => o !== l && o.n && o.label === l.label);
  const link = (l) => {
    const n = twin(l) ? l.n : '', tip = esc(`${l.title || l.label}${n ? ` ${n}` : ''}`);
    return `<a class="act" href="${esc(l.url)}" target="_blank" rel="noopener noreferrer" aria-label="${tip}" data-tip="${tip}">${linkIcon(l.label, l.url)}${n}</a>`;
  };
  return kept.length ? `<nav class="links" aria-label="Links">${kept.map(link).join('')}</nav>` : '';
}
