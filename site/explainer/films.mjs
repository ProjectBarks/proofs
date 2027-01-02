// Puts narrated explainers in the place of the gallery's animations while the site is built.
// embed.py copies this file into the staged generator and writes films.json beside it.
import fs from 'node:fs';
import { ICON, esc } from '../src/markup.js';

const films = JSON.parse(fs.readFileSync('films.json', 'utf8'));
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const pct = (v) => `${+(v * 100).toFixed(2)}%`;
const FULL = '<svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true"><path d="M3.5 7.5v-4h4M12.5 3.5h4v4M16.5 12.5v4h-4M7.5 16.5h-4v-4" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>';

const LIST = '<svg class="list" viewBox="0 0 20 20" width="20" height="20" aria-hidden="true"><path d="M7.5 5.5h9M7.5 10h9M7.5 14.5h9M3.5 5.5h.01M3.5 10h.01M3.5 14.5h.01" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg>';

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

/** `keep` is the pin button, where the gallery has one. */
export function filmFigure(p, keep = '') {
  const { chapters, duration, cues, scene } = p.animation;
  const starts = chapters.length ? chapters.map((c) => c.time) : [0];
  const segs = starts.map((s, i) => `<div class="seg" style="left:${pct(s / duration)};width:${pct(((starts[i + 1] ?? duration) - s) / duration)}"><div><i class="ahead"></i><i class="done"></i></div></div>`).join('');
  const now = chapters.length > 1 ? `<button type="button" class="now-name" aria-expanded="false" disabled><span>${esc(chapters[0].title)}</span>${ICON.chevron || ''}${LIST}</button><div class="now-list" role="group" aria-label="Chapters" hidden></div>` : '';
  const pin = p.body && !p.rediscovered ? keep : '';
  return `<figure class="film" data-film="${esc(scene.film)}"><div class="stage"><div class="view" role="img" aria-label="Explainer: ${esc(p.title)}"></div><div class="idle">Loading the explainer</div></div>`
    + `<div class="controls"><button type="button" class="play" aria-label="Play" disabled>${ICON.play}</button>`
    + `<div class="audio on"><button type="button" class="sound" aria-label="Sound" aria-pressed="true" title="Turn sound off">${ICON.on}</button>`
    + '<div class="level"><input class="volume" type="range" min="0" max="100" step="5" value="100" aria-label="Volume" aria-valuetext="100%" style="--done:100%"></div></div>'
    + `<div class="scrub track" role="slider" tabindex="0" aria-label="Explainer position" aria-valuemin="0" aria-valuemax="${duration}" aria-valuenow="0"><div class="segs">${segs}</div><i class="knob"></i></div>`
    + `<span class="time"><span>0:00</span><span> / ${clock(duration)}</span></span><div class="now">${now}</div>${pin}`
    + '<button type="button" class="cc" aria-label="Captions" aria-pressed="false" title="Turn captions on" disabled><span>CC</span></button>'
    + '<button type="button" class="speed" aria-label="Playback speed" disabled>1×</button>'
    + `<button type="button" class="full" aria-label="Full screen" title="Full screen" disabled>${FULL}</button></div>`
    + `<div class="subs"><div><div class="say">${cues.map((c) => `<p>${esc(c)}</p>`).join('')}</div></div></div></figure>`;
}
