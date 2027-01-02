// Puts narrated explainers in the place of the gallery's animations while the site is built.
// embed.py copies this file into the staged generator and writes films.json beside it.
import fs from 'node:fs';
import { esc } from '../src/markup.js';

const films = JSON.parse(fs.readFileSync('films.json', 'utf8'));
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const pct = (v) => `${+(v * 100).toFixed(2)}%`;
const svg = (d, cls = '') => `<svg${cls ? ` class="${cls}"` : ''} viewBox="0 0 24 24" width="24" height="24" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">${d}</svg>`;
const solid = (d) => `<path d="${d}" fill="currentColor" stroke-width="1.6"/>`;
const SPEAKER = solid('M4 9.5h3l4.5-4v13L7 14.5H4z');
const FRAME = '<rect x="3" y="5" width="18" height="14" rx="2.5"/>';
const CC = 'M10.7 10.2a2.4 2.4 0 1 0 0 3.6M17.3 10.2a2.4 2.4 0 1 0 0 3.6';
const I = {
  play: svg(solid('M8 5.5v13l10.5-6.5z'), 'i-play'),
  pause: svg(solid('M7.5 6h2.5v12H7.5zM14 6h2.5v12H14z'), 'i-pause'),
  replay: svg('<path d="M5 12a7 7 0 1 0 2.2-5.1M5 4.5v4h4"/>', 'i-replay'),
  on: svg(`${SPEAKER}<path d="M15 9.2a4 4 0 0 1 0 5.6M17.6 6.6a7.6 7.6 0 0 1 0 10.8"/>`, 'i-on'),
  off: svg(`${SPEAKER}<path d="M15.5 9.5l5 5m0-5l-5 5"/>`, 'i-off'),
  list: svg('<path d="M9 7h11M9 12h11M9 17h11"/><path d="M4.5 7h.01M4.5 12h.01M4.5 17h.01" stroke-width="2.6"/>'),
  cc: svg(`<rect x="3" y="5.5" width="18" height="13" rx="3"/><path d="${CC}" stroke-width="1.6"/>`, 'i-off')
    + svg(`<rect x="3" y="5.5" width="18" height="13" rx="3" fill="currentColor"/><path d="${CC}" stroke="#1c1c1c" stroke-width="1.8"/>`, 'i-on'),
  speed: svg('<path d="M4.6 17.5a8.5 8.5 0 1 1 14.8 0"/><path class="needle" d="M12 13.5V7.5"/><circle cx="12" cy="13.5" r="1.6" fill="currentColor" stroke="none"/>'),
  check: svg('<path d="M5.5 12.5l4 4 9-9"/>', 'check'),
};
const VIEW = {
  page: `${FRAME}<path d="M7 10h10M7 14h6"/>`,
  float: `${FRAME}<rect x="12" y="11.5" width="6" height="4.5" rx="1" fill="currentColor" stroke="none"/>`,
  split: `${FRAME}<path d="M12 5v14"/>`,
  full: '<path d="M4 9V6a2 2 0 0 1 2-2h3M15 4h3a2 2 0 0 1 2 2v3M20 15v3a2 2 0 0 1-2 2h-3M9 20H6a2 2 0 0 1-2-2v-3"/>',
};
const LEAVE = '<path d="M9 4v3a2 2 0 0 1-2 2H4M20 9h-3a2 2 0 0 1-2-2V4M15 20v-3a2 2 0 0 1 2-2h3M4 15h3a2 2 0 0 1 2 2v3"/>';
const SPEEDS = [0.75, 1, 1.25, 1.5, 2];
const VIEWS = { page: 'Default', float: 'Pinned', split: 'Side by side', full: 'Full screen' };
const item = (v, html) => `<button type="button" role="menuitemradio" aria-checked="false" data-v="${v}">${html}${I.check}</button>`;
const menu = (cls, label, icon, items) => `<div class="pick ${cls}"><button type="button" class="btn"${cls === 'views' ? ' data-is="page"' : ''} aria-haspopup="menu" aria-expanded="false" aria-label="${label}" data-tip="${label}" disabled>${icon}</button>`
  + `<div class="menu" role="menu" aria-label="${label}" hidden><div class="menu-head" aria-hidden="true">${label}</div>${items}</div></div>`;

export const filmOf = (id) => films[id];
export const isFilm = (p) => Boolean(p.animation?.scene?.film);

/** Gives each entry its explainer, once combined entries have taken the animations of their members. */
const give = (p) => {
  const f = films[p.id];
  if (f) Object.assign(p, { caption: '', animation: { ...f, scene: { ...f.scene, marked: p.body.includes(' data-scene="') } } });
};
export function adopt(all) {
  for (const { entry: p, members = [] } of all) {
    give(p);
    if (!members.some((m) => films[m.entry.id])) continue;
    for (const m of members) give(m.entry);
    // A member keeps its own scenes beside its own explainer.
    p.sections = p.sections.map((s, i) => (films[s.of] ? { ...s, member: { ...members[i].entry } } : s));
  }
  return all;
}

/** The body of a paper with its scene markers. `body` is paperBody of paper.mjs. */
export function paperScenes(scenes, r, where, body) {
  if (!scenes.count) return body(scenes.text, r, where);
  const hold = (h) => h.replace(/<p>SCENEX(\d+)X<\/p>\n?/g, (_, i) => scenes.place(`<p>SCENEX${i}X</p><i`).replace('<i', '<i class="held"') + '></i>');
  const held = '<i class="held"( data-scene="[^"]*")></i>';
  const runin = (h) => h.replace(/^<p>/, '<p class="runin">');
  return body(scenes.text, { ...r, block: (s) => hold(r.block(s)) }, where)
    // A marker that opens a block or a proof belongs to the whole of it.
    .replace(new RegExp(`(<div class="blk [^"]*"(?: data-part="\\d+")?)(>(?:(?:<h4>.*?</h4>)?<div class="prose">|<div class="stmt"><span class="blk-title">[^<]*</span>(?: <span class="blk-name">\\(.*?\\)</span>)?<span class="blk-title">\\.</span> |<div class="pf"><span class="pf-title">.*?</span> ))${held}(<p>)?`, 'g'),
      (_, open, inner, at, p) => `${open}${at}${inner}${p ? (inner.endsWith('</span> ') ? runin(p) : p) : ''}`)
    .replace(new RegExp(`<div class="pf"(><span class="pf-title">.*?</span> )${held}(<p>)?`, 'g'), (_, inner, at, p) => `<div class="pf"${at}${inner}${runin(p || '')}`)
    .replace(new RegExp(`${held}(<\\w+)`, 'g'), '$2$1')
    .replace(new RegExp(held, 'g'), '');
}

/** `keep` is the pin button, where the gallery has one. A hidden button takes its place, and the view menu presses it. */
export function filmFigure(p, keep = '') {
  const { chapters, duration, cues, scene } = p.animation;
  const starts = chapters.length ? chapters.map((c) => c.time) : [0];
  const segs = starts.map((s, i) => `<div class="seg" style="left:${pct(s / duration)};width:${pct(((starts[i + 1] ?? duration) - s) / duration)}"><div><i class="ahead"></i><i class="done"></i></div></div>`).join('');
  const now = chapters.length > 1 ? `<div class="now"><button type="button" class="btn now-name" aria-expanded="false" aria-label="Chapters" data-tip="Chapters" disabled><span hidden></span>${I.list}</button><div class="now-list" role="group" aria-label="Chapters" hidden></div></div>` : '';
  const pin = keep && p.body && !p.rediscovered ? '<button type="button" class="keep" hidden disabled></button>' : '';
  return `<figure class="film" data-film="${esc(scene.film)}"><div class="stage"><div class="view" role="img" aria-label="Explainer: ${esc(p.title)}"></div><div class="idle">Loading the explainer</div>`
    + `<div class="subs say">${cues.map((c) => `<p>${esc(c)}</p>`).join('')}</div></div>`
    + `<div class="scrub track" role="slider" tabindex="0" aria-label="Explainer position" aria-valuemin="0" aria-valuemax="${duration}" aria-valuenow="0"><div class="segs">${segs}</div><i class="knob"></i></div>`
    + `<div class="controls"><button type="button" class="btn play" data-is="play" aria-label="Play" data-tip="Play (k)" disabled>${I.play}${I.pause}${I.replay}</button>`
    + `<div class="pill"><div class="audio on"><button type="button" class="btn sound" aria-label="Sound" aria-pressed="true">${I.on}${I.off}</button>`
    + '<div class="level"><input class="volume" type="range" min="0" max="100" step="5" value="100" aria-label="Volume" aria-valuetext="100%" style="--done:100%"></div></div>'
    + `<span class="time" style="--digits:${clock(duration).length}ch"><span>0:00</span><span> / ${clock(duration)}</span></span></div>`
    + `<div class="pill tools">${now}<button type="button" class="btn cc" aria-label="Captions" aria-pressed="false" data-tip="Captions (c)" disabled>${I.cc}</button>`
    + menu('rate', 'Playback speed', `${I.speed}<i class="badge" aria-hidden="true"></i>`, SPEEDS.map((v) => item(v, `<span>${v === 1 ? 'Normal' : `${v}×`}</span>`)).join(''))
    + menu('views', 'View', svg(VIEW.full, 'i-page') + svg(VIEW.float, 'i-float') + svg(VIEW.split, 'i-split') + svg(LEAVE, 'i-full'), Object.entries(VIEWS).map(([v, l]) => item(v, `${svg(VIEW[v])}<span>${l}</span>`)).join(''))
    + `${pin}</div></div></figure>`;
}
