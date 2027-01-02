// Splits the compiled proofs into a small page shell and files the browser fetches when needed.
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { DETAILS, detailsMarkup } from './checks.mjs';
import { TOPICS, compileAll } from './compile.mjs';
import { date, links } from './links.mjs';
import { away, paperCredit } from './paper.mjs';
import { ICON, byTopic, esc, keep, railMarkup, toggle } from '../src/markup.js';

const MATHML = /<span class="katex-mathml">[\s\S]*?<\/math><\/span>/g;
// The MathML stays for screen readers; the TeX source inside it is never shown.
const slim = (h) => h.replace(/<annotation encoding="application\/x-tex">[\s\S]*?<\/annotation>/g, '');
const length = (h) => h.replace(MATHML, '').replace(/<[^>]+>/g, '').replace(/&[#\w]+;/g, ' ').trim().length;
const part = (name, html, cls = '') => (html ? `<section class="part ${cls}"><h3>${name}</h3>${html}</section>` : '');

const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const pct = (v) => `${+(v * 100).toFixed(2)}%`;

const marked = (p) => p.body.includes(' data-scene="');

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
    + `<div class="now">${chapters.length > 1 ? `<button type="button" class="now-name" aria-expanded="false" disabled><span>${esc(chapters[0].title)}</span></button><div class="now-list" role="group" aria-label="Chapters" hidden></div>` : ''}</div>`
    + (marked(p) || p.sections.some((s) => s.member && marked(s.member)) ? keep : '')
    + '<button type="button" class="speed" aria-label="Playback speed" disabled>1×</button></div>'
    + `${caption ? `<figcaption>${caption}</figcaption>` : ''}</figure>`;
}

// The front page keeps to the essentials. One link leads to the references and checks on the proof's own page.
const onward = (p, alone) => (alone ? '' : `<a class="onward" href="./${p.id}/#${DETAILS}">${p.details.refs.length ? 'References and checks' : 'How it was checked'}</a>`);
const row = (inner) => (inner ? `<div class="row">${inner}</div>` : '');
const disclose = (p, label, inner, k, under = '') => row(`<button type="button" class="disclose"${k === undefined ? '' : ` data-k="${k}"`} ${marked(p) ? ' data-scenes' : ''} aria-controls="${p.id}-more" aria-expanded="${Boolean(p.open)}">${toggle(p.rediscovered, (p.body.match(/ data-part="/g) || []).length)}</button>`)
  + `<div class="more" id="${p.id}-more" aria-label="${esc(label)}: ${esc(p.title)}"${p.open ? '' : ' hidden'}>${inner}</div>${under ? `<div class="under">${under}</div>` : ''}`;

const facts = (rows) => {
  const kept = rows.filter(([, v]) => v);
  return kept.length ? `<dl class="facts">${kept.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('')}</dl>` : '';
};
const related = (p) => part('Related proofs', p.links.length ? `<ul>${p.links.map((l) => `<li><a href="#${l.id}">${esc(l.title)}</a></li>`).join('')}</ul>` : '');

// The sections of an answer, numbered. In a combined entry they open it as an overview that leads to each full section.
const sections = (p) => (p.sections.length ? `<ol class="secs"${p.combines ? ' aria-label="Sections of this result"' : ''}>${p.sections.map((s, i) => `<li><span class="num" aria-hidden="true">${i + 1}</span><div>`
  + (s.member ? `<h4><a href="#${s.of}">${s.label}</a></h4>${s.gist}` : `<h4>${s.label}</h4>${s.html}`) + '</div></li>').join('')}</ol>` : '');

const full = (s, i, all) => {
  const m = s.member;
  return `<section class="sec" id="${m.id}"><div class="sec-head"><p class="of">Section ${i + 1} of ${all.length}</p><h3>${s.label}</h3>${s.html}</div>`
    + disclose({ ...m, open: false }, 'Formal proof', '<section class="paper"></section>', i) + '</section>';
};

// Plain text of some markup, for link previews.
const brief = (h) => {
  const t = h.replace(MATHML, '').replace(/<[^>]+>/g, '').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&').replace(/\s+/g, ' ').trim();
  return t.length > 200 ? `${t.slice(0, 200).replace(/\s+\S*$/, '')}…` : t;
};

// What a proof's PDF holds: the proof itself, or for a combined entry the proofs of its sections, and its references.
// A rediscovered proof keeps the credit to the earlier work.
// Authors, subject classes and abstract for a PDF. An abstract is used only when it covers exactly the proofs shown.
function frontMatter(parts, all = {}) {
  const ids = parts.map((p) => p.id), got = ids.map((id) => all[id]);
  if (!got.some(Boolean)) return {};
  const union = (k) => [...new Set(got.flatMap((g) => g?.[k] || []))];
  const covers = got[0]?.covers || [ids[0]];
  const whole = covers.length === ids.length && ids.every((id) => covers.includes(id));
  return { authors: union('authors'), msc: union('msc'), note: got.every((g) => g?.note) ? got[0].note : '', ...(whole && { abstract: got[0]?.abstract, references: got[0]?.references }) };
}

const printable = (p, front) => {
  const parts = p.combines ? p.sections.filter((s) => s.member.source).map((s) => ({ id: s.member.id, heading: s.heading, source: s.member.source })) : p.source ? [{ id: p.id, source: p.source }] : [];
  return parts.length ? { id: p.id, title: p.title, short: p.short, credit: p.rediscovered ? p.given.priority : '', parts, works: p.details.works, front: frontMatter(parts, front) } : null;
};

// Quiet ways to take a proof elsewhere.
function actions(p, alone, prints) {
  const at = alone ? './' : `./${p.id}/`;
  const pdf = (prints || p.checks?.paper) && printable(p) ? `<a class="act pdf" href="${at}${p.id}.pdf" download title="Download the proof as a PDF" aria-label="PDF download: ${esc(p.title)}">${ICON.save}PDF</a>` : '';
  return `<div class="acts">${p.date || ''}${pdf}<button type="button" class="act share" data-href="${at}" aria-label="Share: ${esc(p.title)}">${ICON.share}<span>Share</span></button><span class="told" role="status"></span>${p.outside || ''}</div>`;
}

function entry(p, alone = false, prints = false) {
  const paper = p.checks?.paper, fix = paper && !alone ? away(p.id) : (h) => h;
  const intro = fix(part('Background', p.background) + part('The question', p.question));
  const head = `<h2>${alone ? esc(p.title) : `<a href="./${p.id}/">${esc(p.title)}</a>`}</h2>${actions(p, alone, prints)}`;
  const link = onward(p, alone), end = alone ? detailsMarkup(p.details, related(p) + (paper ? paperCredit(paper) : '')) : '';
  const body = p.open ? fix(p.body) : '';
  const answer = fix(p.statement + sections(p));
  if (p.combines) return head + sections(p) + intro + part('The answer', p.statement, 'answer') + figure(p) + row(link) + p.sections.map(full).join('') + end;
  if (!p.rediscovered) {
    return head + intro + part('The answer', answer, 'answer') + figure(p)
      + disclose(p, 'Formal proof', `<section class="paper">${body}</section>`, undefined, link) + end;
  }
  const top = `${head}<div class="summary">${answer}</div>` + facts([['Earlier work', p.priority]]);
  if (!p.body && !p.animation) return top + row(link) + end;
  return top + disclose(p, 'Details', intro + figure(p) + (p.body ? part('Proof', `<div class="paper">${body}</div>`) : ''), undefined, link) + end;
}

// What the browser needs to guess an entry's height before it loads: fixed pixels, then characters of text.
function size(p) {
  const members = p.sections.map((s) => s.member).filter(Boolean);
  const answer = p.statement + p.sections.map((s) => (s.member ? s.gist : '') + s.html).join('');
  const blocks = (p.rediscovered ? [answer] : [p.background, p.question, answer]).filter(Boolean);
  const paras = blocks.flatMap((b) => b.split(/<\/p>|<\/div>/).map(length).filter(Boolean));
  const text = paras.reduce((a, n) => a + n, 0);
  const facts = length(p.priority);
  let fixed = 16 * paras.length + 12 * Math.ceil(p.title.length / 40) + 60 * p.sections.length;
  if (p.rediscovered) return [fixed + (p.body || p.animation ? 220 : 150), text, facts];
  fixed += 74 * blocks.length + 270 + 40 * ((p.background + p.question).match(/class="sub"/g) || []).length;
  if (members.length) fixed += 320 * members.length - 140;
  if (p.animation) {
    const say = Math.max(0, ...p.animation.lines.map((l) => length(l.html)));
    const captions = p.caption ? [p.caption] : (p.animation.captions || []).map((c) => c.html);
    fixed += 159 + Math.max(50, Math.ceil(say / 80) * 32) + (captions.length ? 16 : 0) + captions.reduce((n, c) => n + Math.ceil(length(c) / 90) * 27, 0) + (p.animation.sections ? 40 : 0);
  }
  return p.sections.length ? [fixed, text, facts, p.sections.length] : [fixed, text, facts];
}

export function buildPage(dir, scenes, prints = false) {
  const hold = !process.env.SHOW_HELD;
  const all = compileAll(dir, hold).map((a) => a.entry);
  const where = fs.existsSync('pages.json') ? JSON.parse(fs.readFileSync('pages.json', 'utf8')) : { site: '', files: {} };
  for (const p of all) {
    p.date = date(p, where.published);
    p.outside = links(p, where);
  }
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
      const html = slim(entry(p, false, prints));
      const members = p.sections.map((s) => s.member).filter(Boolean);
      text += `${p.short} ${p.topic} ${html} ${detailsMarkup(p.details, related(p))} ${p.body} ${members.map((m) => m.body).join(' ')} ${[p, ...members].flatMap((q) => q.animation?.chapters.map((c) => c.title) || []).join(' ')}`.replace(MATHML, '').replace(/<[^>]+>/g, ' ');
      const meta = { id: p.id, title: p.title, importance: p.importance, topic: p.topic };
      if (p.short !== p.title) meta.short = p.short;
      attach(p, meta, p.checks?.paper ? away(p.id) : undefined);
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
      out += `<article class="entry${p.rediscovered ? ' logged' : ''}${p.checks?.paper ? ' printed' : ''}${inline ? '' : ' wait'}" id="${p.id}">${inline ? html : ''}</article>`;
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
    const html = fix(slim(entry({ ...p, date: date(p, where.published), outside: links(p, where) }, true, prints)));
    const meta = attach(p, { id: p.id, title: p.title, importance: p.importance, topic: p.topic }, fix);
    if (members.length) meta.parts = members.map((m) => attach({ ...m, open: false, animation: null }, { id: m.id }, fix));
    const view = p.rediscovered ? 'rediscovered' : 'novel';
    const main = (v) => `<main class="view" data-view="${v}"${v === view ? '' : ' hidden'}>${v === view ? `<article class="entry${p.rediscovered ? ' logged' : ''}${p.checks?.paper ? ' printed' : ''}" id="${p.id}">${html}</article>` : ''}</main>`;
    const data = JSON.stringify({ alone: true, novel: p.rediscovered ? 0 : 1, entries: [meta] }).replace(/</g, '\\u003c');
    pages.push({
      id: p.id, title: p.title, url: `${where.site}${p.id}/`, doc: printable(p, where.front), given: Boolean(p.checks?.paper),
      about: brief(p.statement || p.sections.map((s) => s.gist || s.html).join(' ') || p.question || ''),
      html: `<div id="app" class="alone"><header class="top"><nav class="tabs" aria-label="Site"><a href="../${p.rediscovered ? '#rediscovered' : ''}">${ICON.back}All proofs</a></nav></header>${railMarkup(0)}${main('novel')}${main('rediscovered')}</div><script type="application/json" id="index">${data}</script>`,
    });
  };
  all.forEach(single);
  for (const g of all) {
    for (const { member: m } of g.sections) {
      if (!m) continue;
      text += `${m.title} ${m.background} ${m.question} ${m.statement} ${m.caption} ${detailsMarkup(m.details)} ${m.sections.map((s) => s.label + s.html).join(' ')}`.replace(MATHML, '').replace(/<[^>]+>/g, ' ');
      single({ ...m, body: m.own ?? m.body, links: [{ id: g.id, title: g.title }] });
    }
  }

  const words = add(Object.fromEntries(all.map((p) => [p.id, p.words])));
  const data = JSON.stringify({ words, novel: novel.length, entries: index }).replace(/</g, '\\u003c');
  const inside = Object.fromEntries(index.flatMap((m) => (m.parts || []).map((s) => [s.id, m.id])));
  return { files, text, inside, pages, html: `<div id="app">${body}</div><script type="application/json" id="index">${data}</script>` };
}
