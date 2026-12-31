// Splits the compiled proofs into a small page shell and files the browser fetches when needed.
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { checksMarkup } from './checks.mjs';
import { TOPICS, compileAll } from './compile.mjs';
import { ICON, byTopic, esc, railMarkup, toggle } from '../src/markup.js';

const MATHML = /<span class="katex-mathml">[\s\S]*?<\/math><\/span>/g;
// The MathML stays for screen readers; the TeX source inside it is never shown.
const slim = (h) => h.replace(/<annotation encoding="application\/x-tex">[\s\S]*?<\/annotation>/g, '');
const length = (h) => h.replace(MATHML, '').replace(/<[^>]+>/g, '').replace(/&[#\w]+;/g, ' ').trim().length;
const part = (name, html, cls = '') => (html ? `<section class="part ${cls}"><h3>${name}</h3>${html}</section>` : '');

const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const pct = (v) => `${+(v * 100).toFixed(2)}%`;

function figure(p) {
  if (!p.animation) return '';
  const { chapters, lines, duration, sections = [], captions = [] } = p.animation;
  const starts = chapters.length ? chapters.map((c) => c.time) : [0];
  const span = (a, b = duration) => `style="left:${pct(a / duration)};width:${pct((b - a) / duration)}"`;
  // A merged animation marks where each section begins and names the sections under the bar.
  const turns = new Set(sections.slice(1).map((s) => s.time));
  const segs = starts.map((s, i) => `<div class="seg${turns.has(s) ? ' turn' : turns.has(starts[i + 1]) ? ' ends' : ''}" ${span(s, starts[i + 1])}><div><i class="ahead"></i><i class="done"></i></div></div>`).join('');
  const spans = sections.length ? `<div class="spans" role="group" aria-label="Sections of this animation">${sections.map((s, i) => `<button type="button" disabled style="flex-grow:${Math.max(1, Math.round((sections[i + 1]?.time ?? duration) - s.time))}" title="${esc(s.label)}"><span>${s.n ? `<b>${s.n}</b>` : ''}${esc(s.label)}</span></button>`).join('')}</div>` : '';
  const caption = p.caption || captions.map((c) => `<span class="part-cap"><b>${c.n}</b>${c.html}</span>`).join('');
  return `<figure><div class="say">${lines.map((l) => `<p>${l.html}</p>`).join('')}<div class="on idle">Loading the animation</div></div>`
    + `<div class="stage"><canvas role="img" aria-label="Animation: ${esc(p.title)}"></canvas></div>`
    + `<div class="scrub track" role="slider" tabindex="0" aria-label="Animation position" aria-valuemin="0" aria-valuemax="${duration}" aria-valuenow="0"><div class="segs">${segs}</div><i class="knob"></i></div>${spans}`
    + `<div class="controls"><button type="button" class="play" aria-label="Play" disabled>${ICON.play}</button>`
    + `<div class="audio"><button type="button" class="sound" aria-label="Sound" aria-pressed="false" title="Turn sound on">${ICON.off}</button>`
    + '<div class="level"><input class="volume" type="range" min="0" max="100" step="5" value="80" aria-label="Volume" aria-valuetext="80%" style="--done:80%"></div></div>'
    + `<span class="time">0:00 / ${clock(duration / 0.75)}</span>`
    + `<div class="now">${chapters.length > 1 ? `<button type="button" class="now-name" aria-expanded="false" disabled><span>${esc(chapters[0].title)}</span>${ICON.chevron}</button><div class="now-list" role="group" aria-label="Chapters" hidden></div>` : ''}</div>`
    + '<button type="button" class="speed" aria-label="Playback speed" disabled>1×</button></div>'
    + `${caption ? `<figcaption>${caption}</figcaption>` : ''}</figure>`;
}

const disclose = (p, label, inner, k) => `<button type="button" class="disclose"${k === undefined ? '' : ` data-k="${k}"`} aria-controls="${p.id}-more" aria-expanded="${Boolean(p.open)}">${toggle(p.rediscovered, p.open)}</button>`
  + `<div class="more" id="${p.id}-more" aria-label="${esc(label)}: ${esc(p.title)}"${p.open ? '' : ' hidden'}>${inner}</div>`;

const facts = (rows) => {
  const kept = rows.filter(([, v]) => v);
  return kept.length ? `<dl class="facts">${kept.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('')}</dl>` : '';
};
const related = (p) => ['Related', p.links.map((l) => `<a href="#${l.id}">${esc(l.title)}</a>`).join('<br>')];
const status = (p) => ['Status', p.priority && `<span class="status">${esc(p.statusLabel)}.</span> ${p.priority}`];

// The sections of an answer, numbered. In a combined entry they open it as an overview that leads to each full section.
const sections = (p) => (p.sections.length ? `<ol class="secs"${p.combines ? ' aria-label="Sections of this result"' : ''}>${p.sections.map((s, i) => `<li><span class="num" aria-hidden="true">${i + 1}</span><div>`
  + (s.member ? `<h4><a href="#${s.of}">${s.label}</a></h4>${s.gist}` : `<h4>${s.label}</h4>${s.html}`) + '</div></li>').join('')}</ol>` : '');

const full = (s, i, all) => {
  const m = s.member;
  return `<section class="sec" id="${m.id}"><div class="sec-head"><p class="of">Section ${i + 1} of ${all.length}</p><h3>${s.label}</h3>${s.html}</div>`
    + facts([status(m), ['Source', m.source], ['Check', m.checked]])
    + disclose({ ...m, open: false }, 'Formal proof', '<section class="paper"></section>', i) + '</section>';
};

// Plain text of some markup, for link previews.
const brief = (h) => {
  const t = h.replace(MATHML, '').replace(/<[^>]+>/g, '').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&').replace(/\s+/g, ' ').trim();
  return t.length > 200 ? `${t.slice(0, 200).replace(/\s+\S*$/, '')}…` : t;
};

function entry(p, alone = false) {
  const intro = part('Background', p.background) + part('The question', p.question);
  const head = `<h2>${alone ? esc(p.title) : `<a href="./${p.id}/">${esc(p.title)}</a>`}</h2>${checksMarkup(p.checks)}`;
  const body = p.open ? p.body : '';
  const answer = p.statement + sections(p);
  if (p.combines) return head + sections(p) + intro + part('The answer', p.statement, 'answer') + figure(p) + facts([status(p), ['Source', p.source], ['Check', p.checked], related(p)]) + p.sections.map(full).join('');
  if (!p.rediscovered) {
    return head + intro + part('The answer', answer, 'answer') + figure(p)
      + facts([status(p), ['Source', p.source], ['Check', p.checked], related(p)])
      + disclose(p, 'Formal proof', `<section class="paper">${body}</section>`);
  }
  const top = `${head}<div class="summary">${answer}</div>` + facts([['Earlier work', p.priority], ['Source', p.source], ['Our proof', p.checked], related(p)]);
  if (!p.body && !p.animation) return top;
  return top + disclose(p, 'Details', intro + figure(p) + (p.body ? part('Proof', `<div class="paper">${body}</div>`) : ''));
}

// What the browser needs to guess an entry's height before it loads: fixed pixels, then characters of text.
function size(p) {
  const members = p.sections.map((s) => s.member).filter(Boolean);
  const answer = p.statement + p.sections.map((s) => (s.member ? s.gist : '') + s.html).join('');
  const blocks = (p.rediscovered ? [answer] : [p.background, p.question, answer]).filter(Boolean);
  const paras = blocks.flatMap((b) => b.split(/<\/p>|<\/div>/).map(length).filter(Boolean));
  const text = paras.reduce((a, n) => a + n, 0);
  const facts = (members.length ? members : [p]).reduce((n, q) => n + length(q.priority + q.source + q.checked) + 36, 0) + p.links.reduce((n, l) => n + l.title.length + 10, 0);
  let fixed = 16 * paras.length + 12 * Math.ceil(p.title.length / 40) + 60 * p.sections.length;
  const c = p.checks, shown = checksMarkup(c).replace(/<details>[\s\S]*?<\/details>/g, '');
  const more = Math.round(1.3 * length(shown));
  if (c) fixed += 110 + 22 * (shown.match(/<tr/g) || []).length + 20 * Math.min(c.read.length, 3);
  if (p.rediscovered) return [fixed + 130 + (p.body || p.animation ? 56 : 0), text, facts + more];
  fixed += 74 * blocks.length + 380 + 40 * ((p.background + p.question).match(/class="sub"/g) || []).length;
  if (members.length) fixed += 420 * members.length - 200;
  if (p.animation) {
    const say = Math.max(0, ...p.animation.lines.map((l) => length(l.html)));
    const captions = p.caption ? [p.caption] : (p.animation.captions || []).map((c) => c.html);
    fixed += 159 + Math.max(50, Math.ceil(say / 80) * 32) + (captions.length ? 16 : 0) + captions.reduce((n, c) => n + Math.ceil(length(c) / 90) * 27, 0) + (p.animation.sections ? 40 : 0);
  }
  return p.sections.length ? [fixed, text, facts + more, p.sections.length] : [fixed, text, facts + more];
}

export function buildPage(dir, scenes) {
  const hold = !process.env.SHOW_HELD;
  const all = compileAll(dir, hold).map((a) => a.entry);
  const where = fs.existsSync('pages.json') ? JSON.parse(fs.readFileSync('pages.json', 'utf8')) : { site: '', files: {} };
  const novel = all.filter((p) => !p.rediscovered), known = all.filter((p) => p.rediscovered);
  const files = new Map();
  // Files are named by their content; the index keeps only the hash.
  const add = (value) => {
    const data = JSON.stringify(value);
    const f = crypto.createHash('sha256').update(data).digest('base64url').slice(0, 11);
    files.set(`${f}.json`, data);
    return f;
  };

  const attach = (q, to, fix = (h) => h) => {
    if (q.body && !q.open) to.proof = add(fix(slim(q.body)));
    if (q.animation) {
      if (q.animation.scene) to.scene = add(q.animation.scene);
      else {
        const { hash: _, ...scene } = JSON.parse(fs.readFileSync(path.join(scenes, `${q.animation.of || q.id}.json`), 'utf8'));
        to.scene = add({ ...scene, marks: q.animation.marks });
      }
    }
    return to;
  };
  const index = [];
  let text = '';
  const view = (list) => {
    let out = '', chunk = [], bytes = 0;
    const flush = () => {
      if (!chunk.length) return;
      const f = add(Object.fromEntries(chunk.map((c) => [c.id, c.html])));
      for (const c of chunk) c.meta.chunk = f;
      chunk = []; bytes = 0;
    };
    list.forEach((p, i) => {
      const html = slim(entry(p));
      const members = p.sections.map((s) => s.member).filter(Boolean);
      text += `${p.short} ${p.topic} ${html} ${p.body} ${members.map((m) => m.body).join(' ')} ${[p, ...members].flatMap((q) => q.animation?.chapters.map((c) => c.title) || []).join(' ')}`.replace(MATHML, '').replace(/<[^>]+>/g, ' ');
      const meta = { id: p.id, title: p.title, importance: p.importance, topic: p.topic };
      if (p.short !== p.title) meta.short = p.short;
      attach(p, meta);
      if (members.length) meta.parts = members.map((m) => attach({ ...m, open: false, animation: null }, { id: m.id }));
      if (p.aliases) meta.also = p.aliases;
      // The first novel entry can show on the first screen, so it ships inside the page.
      const inline = !p.rediscovered && i === 0;
      if (!inline) {
        meta.size = size(p);
        if (bytes && bytes + html.length > 40000) flush();
        chunk.push({ id: p.id, html, meta });
        bytes += html.length;
      }
      index.push(meta);
      out += `<article class="entry ${p.rediscovered ? 'logged' : `s-${p.status}`}${inline ? '' : ' wait'}" id="${p.id}">${inline ? html : ''}</article>`;
    });
    flush();
    return out;
  };

  // A short gallery needs no index; every proof is on the page and in the side navigator.
  const topics = novel.length > 10 ? byTopic(novel, TOPICS).map(([t, g]) => `<div><h4>${esc(t)}</h4>${g.map((p) => `<a href="#${p.id}">${esc(p.short)}</a>`).join('')}</div>`).join('') : '';
  // The switch between sections appears only when there are rediscovered proofs to switch to.
  const tabs = known.length ? `
  <nav class="tabs" aria-label="Sections">
    <a href="#novel" data-view="novel" aria-current="page">Novel <span>${novel.length}</span></a>
    <a href="#rediscovered" data-view="rediscovered">Rediscovered <span>${known.length}</span></a>
  </nav>` : '';
  const body = `<header class="top"><h1>Proofs</h1>${tabs}</header>${railMarkup(novel.length)}`
    + `<main class="view" data-view="novel"><div class="lead"><p>Open questions in mathematics that we settled, each with a proof checked independently in Lean.</p></div>${topics ? `<nav class="topics" aria-label="Proofs by topic">${topics}</nav>` : novel.length ? '' : '<p class="lead">No proofs yet.</p>'}${view(novel)}</main>`
    + (known.length ? `<main class="view" data-view="rediscovered" hidden><div class="lead"><p>Results we proved and then learned someone else had already settled. The credit goes to the earlier work linked in each entry.</p></div>${view(known)}</main>` : '');
  // Each proof's own page. A proof combined into another gets a page too.
  const pages = [];
  const ids = new Set(all.flatMap((p) => [p.id, ...p.sections.filter((s) => s.member).map((s) => s.member.id)]));
  const single = (p) => {
    const members = p.sections.map((s) => s.member).filter(Boolean);
    const here = new Set([p.id, ...members.map((m) => m.id)]);
    // Links to other proofs lead to their own pages.
    const fix = (h) => h.replace(/href="#([\w-]+)"/g, (m, id) => (here.has(id) || !ids.has(id) ? m : `href="../${id}/"`));
    const html = fix(slim(entry(p, true)));
    const meta = attach(p, { id: p.id, title: p.title, importance: p.importance, topic: p.topic }, fix);
    if (members.length) meta.parts = members.map((m) => attach({ ...m, open: false, animation: null }, { id: m.id }, fix));
    const view = p.rediscovered ? 'rediscovered' : 'novel';
    const main = (v) => `<main class="view" data-view="${v}"${v === view ? '' : ' hidden'}>${v === view ? `<article class="entry ${p.rediscovered ? 'logged' : `s-${p.status}`}" id="${p.id}">${html}</article>` : ''}</main>`;
    const source = where.files[p.id] ? `<a href="${esc(where.files[p.id])}" target="_blank" rel="noopener noreferrer">Source files</a>` : '';
    const data = JSON.stringify({ alone: true, novel: p.rediscovered ? 0 : 1, entries: [meta] }).replace(/</g, '\\u003c');
    pages.push({
      id: p.id, title: p.title, url: `${where.site}${p.id}/`,
      about: brief(p.statement || p.sections.map((s) => s.gist || s.html).join(' ') || p.question || ''),
      html: `<div id="app" class="alone"><header class="top"><nav class="tabs" aria-label="Site"><a href="../${p.rediscovered ? '#rediscovered' : ''}">← All proofs</a>${source}</nav></header>${railMarkup(0)}${main('novel')}${main('rediscovered')}</div><script type="application/json" id="index">${data}</script>`,
    });
  };
  all.forEach(single);
  for (const g of all) {
    for (const { member: m } of g.sections) {
      if (!m) continue;
      text += `${m.title} ${m.background} ${m.question} ${m.statement} ${m.caption} ${m.checked} ${m.sections.map((s) => s.label + s.html).join(' ')}`.replace(MATHML, '').replace(/<[^>]+>/g, ' ');
      single({ ...m, links: [{ id: g.id, title: g.title }] });
    }
  }

  const words = add(Object.fromEntries(all.map((p) => [p.id, p.words])));
  const data = JSON.stringify({ words, novel: novel.length, entries: index }).replace(/</g, '\\u003c');
  const inside = Object.fromEntries(index.flatMap((m) => (m.parts || []).map((s) => [s.id, m.id])));
  return { files, text, inside, pages, html: `<div id="app">${body}</div><script type="application/json" id="index">${data}</script>` };
}
