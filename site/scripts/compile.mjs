import fs from 'node:fs';
import crypto from 'node:crypto';
import path from 'node:path';
import katex from 'katex';
import MarkdownIt from 'markdown-it';
import YAML from 'yaml';
import { details, joinChecks, loadChecks, withheld } from './checks.mjs';
import { merge } from './merge.mjs';
import { citing, paperBody } from './paper.mjs';
import { moveScenes, takeScenes } from './scenes.mjs';

export const STATUSES = {
  'new': { rank: 0, label: 'New result' },
  'likely-new': { rank: 1, label: 'Likely new' },
  'previously-solved': { rank: 2, label: 'Rediscovered' },
};
// Where the most important entry goes in each section: 'top' or 'bottom'.
export const MOST_IMPORTANT_AT = 'bottom';
// Topic columns, in the order shown. An entry without a topic goes under OTHER.
export const TOPICS = ['Networks', 'Geometry', 'Algebra and order', 'Analysis'];
const OTHER = 'Other';
const SECTIONS = ['Background', 'Question', 'Figure', 'Proof'];
const KINDS = ['Definition', 'Theorem', 'Conjecture', 'Lemma', 'Construction', 'Corollary', 'Remark', 'Conclusion'];

const COLORS = { blue: '#58C4DD', gold: '#F7D96F', teal: '#5CD0B3', red: '#FC6255', green: '#83C167' };

const SCENE = /^```manim\n([\s\S]*?)^```\s*$/m;
const LIB = new URL('../manim/', import.meta.url);
export const extractScene = (src) => src.match(SCENE)?.[1] ?? null;
export const sceneHash = (code) => {
  const h = crypto.createHash('sha256').update(code);
  for (const f of ['gallery.py', 'record.py', 'config.yml']) h.update(fs.readFileSync(new URL(f, LIB)));
  return h.digest('hex');
};

const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

function tex(src, display, where) {
  try {
    const colored = src.replace(/\\(blue|gold|teal|red|green)(?=\s*\{)/g, (_, c) => `\\textcolor{${COLORS[c]}}`);
    return katex.renderToString(colored, { displayMode: display, throwOnError: true, strict: 'ignore' });
  } catch (e) {
    throw new Error(`${where}: ${e.message}`);
  }
}

function renderer(where, kept = false) {
  const store = [];
  const md = new MarkdownIt({ html: false, typographer: true });
  md.renderer.rules.link_open = (tokens, i, opts, env, self) => {
    const href = tokens[i].attrGet('href') || '';
    if (!/^(https?:|#)/.test(href)) throw new Error(`${where}: unsupported link ${href}`);
    if (!href.startsWith('#')) {
      tokens[i].attrSet('target', '_blank');
      tokens[i].attrSet('rel', 'noopener noreferrer');
    }
    return self.renderToken(tokens, i, opts);
  };
  const hold = (html) => `MATHX${store.push(html) - 1}X`;
  const protect = (s) =>
    s
      .replace(/\$\$([\s\S]+?)\$\$/g, (_, m) => { const h = hold(`<div class="eq">${tex(m.trim(), true, where)}</div>`); return kept ? h : `\n\n${h}\n\n`; })
      .replace(/\$([^$\n](?:[^$]*?[^$\n\\])?)\$/g, (_, m) => hold(tex(m, false, where)));
  const restore = (h) =>
    h
      .replace(/<h3>([\s\S]*?)<\/h3>/g, '<h4 class="sub">$1</h4>')
      .replace(/<p>MATHX(\d+)X<\/p>/g, (all, i) => (store[i].startsWith('<div') ? store[i] : all))
      .replace(/MATHX(\d+)X/g, (_, i) => store[i]);
  return {
    block: (s) => restore(md.render(protect(s))),
    inline: (s) => restore(md.renderInline(protect(String(s).trim()))),
  };
}

function compileBody(scenes, r, where) {
  const counts = {};
  const out = [], parts = [];
  const chunks = scenes.text.split(/^### /m);
  const block = (s) => scenes.place(r.block(s));
  if (chunks[0].trim()) out.push(`<div class="prose">${block(chunks[0])}</div>`);
  for (const chunk of chunks.slice(1)) {
    const nl = chunk.includes('\n') ? chunk.indexOf('\n') : chunk.length;
    const head = chunk.slice(0, nl).trim();
    const [at, rest] = scenes.lead(chunk.slice(nl + 1));
    const [kind, name] = head.split('|').map((s) => s.trim());
    if (kind === 'Part') {
      if (!name) throw new Error(`${where}: name each part of the proof, as "### Part | name"`);
      const n = parts.push(r.inline(name));
      out.push(`<div class="blk stage-of" data-part="${n}"${at}><h4><span>${n}</span><b>${parts[n - 1]}</b></h4>${rest.trim() ? `<div class="prose">${block(rest)}</div>` : ''}</div>`);
      continue;
    }
    if (!KINDS.includes(kind)) throw new Error(`${where}: unknown block "### ${head}". Use one of ${KINDS.join(', ')}`);
    counts[kind] = (counts[kind] || 0) + 1;
    const numbered = ['Lemma', 'Definition'].includes(kind);
    const title = numbered ? `${kind} ${counts[kind]}` : kind;
    if (kind === 'Conclusion') {
      const inner = scenes.runin(block(rest));
      out.push(`<div class="blk blk-conclusion"${at}><div class="pf"><span class="pf-title">${name ? r.inline(name) : 'Proof of the Theorem'}.</span> ${inner}</div></div>`);
      continue;
    }
    const [stmt, ...proofs] = rest.split(/^#### /m);
    let html = `<div class="blk blk-${kind.toLowerCase()}"${at}><div class="stmt"><span class="blk-title">${title}</span>`;
    if (name) html += ` <span class="blk-name">(${r.inline(name)})</span>`;
    html += `<span class="blk-title">.</span> ${scenes.runin(block(stmt))}</div>`;
    for (const p of proofs) {
      const i = p.indexOf('\n');
      const label = p.slice(0, i).trim();
      const [here, text] = scenes.lead(p.slice(i + 1));
      const inner = scenes.runin(block(text));
      html += `<div class="pf"${here}><span class="pf-title">${esc(label)}.</span> ${inner}</div>`;
    }
    out.push(html + '</div>');
  }
  if (!counts.Theorem) throw new Error(`${where}: the proof needs a "### Theorem" block`);
  if (parts.length === 1) throw new Error(`${where}: a proof split into parts needs at least two "### Part | name" blocks`);
  if (parts.length) out.unshift(`<nav class="contents" aria-label="Parts of this proof"><ol>${parts.map((t, i) => `<li><button type="button" data-go="${i + 1}"><span>${i + 1}</span><b>${t}</b></button></li>`).join('')}</ol></nav>`);
  return out.join('\n');
}

// "### Label" lines split the answer into sections. In a combined entry each is "### Label | <id of an entry>".
function splitSections(lead, where) {
  const [intro, ...chunks] = lead.split(/^### /m);
  const sections = chunks.map((c) => {
    const nl = c.includes('\n') ? c.indexOf('\n') : c.length;
    const head = c.slice(0, nl).trim(), text = c.slice(nl + 1).trim();
    const m = head.match(/^(.*?)\s*\|\s*([a-z0-9][a-z0-9-]*)$/);
    const label = m ? m[1] : head;
    if (!label || !text) throw new Error(`${where}: section "### ${head}" needs a label and some text`);
    return { label, of: m?.[2], text };
  });
  if (sections.length === 1) throw new Error(`${where}: an answer split into sections needs at least two "### Label" sections`);
  return { intro: intro.trim(), sections };
}

// A section label as plain text, for the controls of an animation.
const plainText = (s) => s.replace(/\$([^$]*)\$/g, (_, m) => m.replace(/\\(?:blue|gold|teal|red|green)\{([^}]*)\}/g, '$1').replace(/\\[a-z]+|[{}]/gi, '')).replace(/[*_`]/g, '');

// Words a reader might search for, without math or markup.
const searchable = (src) => [...new Set(src.replace(/\$\$[\s\S]*?\$\$|\$[^$]*\$/g, ' ').replace(/\]\([^)]*\)/g, ' ')
  .normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase().match(/[a-z0-9]{3,}/g) || [])].join(' ');

// Further works to cite, by entry id.
let further;
const cited = () => (further ||= (fs.existsSync('pages.json') && JSON.parse(fs.readFileSync('pages.json', 'utf8')).references) || {});

export function compileEntry(file) {
  const id = path.basename(file, '.md');
  const where = `proofs/${id}.md`;
  let src = fs.readFileSync(file, 'utf8').replace(/\r\n/g, '\n');
  const fm = src.match(/^---\n([\s\S]*?)\n---\n/);
  if (!fm) throw new Error(`${where}: missing front matter`);
  const meta = YAML.parse(fm[1]);
  src = src.slice(fm[0].length);
  const combines = meta.combines || null, related = meta.related || [];
  for (const [k, v] of [['combines', combines || []], ['related', related]]) {
    if (!Array.isArray(v) || v.some((x) => typeof x !== 'string')) throw new Error(`${where}: "${k}" must be a list of entry ids`);
  }
  if (combines && combines.length < 2) throw new Error(`${where}: "combines" needs at least two entries`);
  // A combined entry takes what it leaves out from the entries it combines.
  for (const k of combines ? ['title'] : ['title', 'source']) if (!meta[k]) throw new Error(`${where}: missing "${k}"`);
  if (meta.status && !STATUSES[meta.status]) throw new Error(`${where}: status must be one of ${Object.keys(STATUSES).join(', ')}`);
  if (!combines && meta.merge !== undefined) throw new Error(`${where}: "merge" belongs in the front matter of a combined entry`);
  if (combines && meta.status === 'previously-solved') throw new Error(`${where}: only novel entries can be combined`);

  if (meta.topic && !TOPICS.includes(meta.topic)) throw new Error(`${where}: topic must be one of ${TOPICS.join(', ')}`);
  if (!(combines && meta.importance === undefined) && !(Number.isFinite(meta.importance) && meta.importance >= 0 && meta.importance <= 100)) throw new Error(`${where}: "importance" must be a number from 0 to 100`);

  const scene = extractScene(src);
  src = src.replace(SCENE, '');
  const metaFile = path.resolve(path.dirname(file), '..', 'animations', `${id}.json`);
  if (scene && !fs.existsSync(metaFile)) throw new Error(`${where}: animation not rendered. Run: npm run render -- ${id}`);
  const anim = scene ? JSON.parse(fs.readFileSync(metaFile, 'utf8')) : null;
  if (anim && anim.hash !== sceneHash(scene)) console.warn(`${where}: the Manim scene changed since it was rendered. Run: npm run render -- ${id}`);

  const parts = {};
  const [lead, ...secs] = src.split(/^## /m);
  for (const s of secs) {
    const i = s.indexOf('\n');
    parts[s.slice(0, i).trim()] = s.slice(i + 1);
  }
  if (!lead.trim()) throw new Error(`${where}: missing plain-language statement`);
  const rediscovered = meta.status === 'previously-solved';
  if (rediscovered && !/\]\(https?:/.test(meta.priority)) throw new Error(`${where}: "priority" must link to the earlier proof`);
  if (!rediscovered && !combines && !parts.Proof) throw new Error(`${where}: missing "## Proof"`);
  if (combines && (scene || parts.Proof)) throw new Error(`${where}: a combined entry shows the merged animations and the proofs of its entries; leave out its own`);
  for (const k of Object.keys(parts)) if (!SECTIONS.includes(k)) throw new Error(`${where}: unknown section "## ${k}". Use ${SECTIONS.join(', ')}`);
  let r = renderer(where);
  const scenes = takeScenes(parts.Proof || '', anim);
  // Manim-style text: \\ breaks a line and \quad is a space.
  const line = (t) => r.inline(t.replace(/\\\\/g, ' ').replace(/\$\\quad\$|\\quad/g, ' '));
  const { intro, sections } = splitSections(lead, where);
  for (const s of sections) {
    if (combines && !combines.includes(s.of)) throw new Error(`${where}: write each section as "### Label | <id>", with an id from "combines"`);
    if (!combines && s.of) throw new Error(`${where}: "### ${s.label} | ${s.of}" needs "combines" in the front matter`);
  }
  if (combines && (sections.length !== combines.length || new Set(sections.map((s) => s.of)).size !== combines.length)) throw new Error(`${where}: give each entry in "combines" one section`);
  const status = meta.status || 'likely-new';
  const checks = combines ? null : loadChecks(file, id, r);
  const paper = checks?.paper;
  if (paper) {
    r = citing(renderer(where, true), paper.references.length);
    Object.assign(checks, loadChecks(file, id, r));
  }
  const about = { source: meta.source, checked: meta.checked || 'Lean proof independently checked', related: cited()[id] || [], checks };
  return {
    about,
    scene,
    raw: anim,
    lost: scenes.lost,
    noTopic: !meta.topic && !combines,
    stale: Boolean(anim && anim.hash !== sceneHash(scene)),
    entry: {
      id,
      title: meta.title,
      short: meta.short || meta.title,
      topic: meta.topic || OTHER,
      given: meta,
      combines,
      related,
      words: searchable([lead, parts.Background, parts.Question, meta.source].join(' ')),
      status,
      statusLabel: STATUSES[status].label,
      rank: STATUSES[status].rank,
      rediscovered,
      importance: meta.importance,
      open: meta.open,
      background: parts.Background ? r.block(parts.Background) : '',
      question: parts.Question ? r.block(parts.Question) : '',
      statement: intro ? r.block(intro) : '',
      sections: sections.map((s) => {
        // In a combined entry the first paragraph goes in the overview and the rest opens the full section.
        const [gist, ...more] = s.of ? s.text.split(/\n\s*\n/) : [''];
        return { label: r.inline(s.label), heading: s.label, name: s.of && plainText(s.label), of: s.of, html: r.block(more.length ? more.join('\n\n') : s.text), gist: gist && r.block(gist) };
      }),
      priority: rediscovered ? r.inline(meta.priority) : '',
      details: combines ? null : details([about], checks, r),
      caption: parts.Figure ? r.inline(parts.Figure) : '',
      animation: anim && { marks: meta.sound, duration: anim.duration, chapters: anim.chapters, lines: (anim.lines || []).map((l) => ({ time: l.time, html: l.text ? line(l.text) : '' })) },
      body: paper ? paperBody(parts.Proof || '', r, where) : parts.Proof ? compileBody(scenes, r, where) : '',
      source: parts.Proof ? scenes.text.replace(/^SCENEX\d+X$/gm, '') : '',
      checks,
    },
  };
}

// Folds the entries a combined entry names into its sections. Their files stay where they are.
// An entry that turns out to be rediscovered leaves the group and stands alone again.
function combine(all, held) {
  const byId = new Map(all.map((a) => [a.entry.id, a]));
  const home = new Map(), gone = new Set();
  for (const a of all) {
    const g = a.entry;
    if (!g.combines) continue;
    const where = `proofs/${g.id}.md`;
    for (const id of g.combines) {
      const m = byId.get(id);
      if (!m) throw new Error(`${where}: "combines" names ${id}, which has no file`);
      if (m.entry.combines) throw new Error(`${where}: ${id} is itself a combined entry`);
      if (home.has(id)) throw new Error(`${where}: ${id} is already combined into ${home.get(id)}`);
      home.set(id, g.id);
    }
    const novel = g.sections.filter((s) => !byId.get(s.of).entry.rediscovered);
    if (novel.length < g.sections.length) console.warn(`warning: ${g.id} leaves out ${g.sections.filter((s) => !novel.includes(s)).map((s) => s.of).join(', ')}, now rediscovered. Check its shared text.`);
    const kept = novel.filter((s) => !held.has(s.of));
    if (kept.length < 2) { gone.add(g.id); continue; }
    a.members = kept.map((s) => byId.get(s.of));
    const ms = a.members.map((m) => m.entry);
    const top = ms.reduce((x, y) => (y.importance > x.importance ? y : x));
    const status = g.given.status || (ms.some((m) => m.status === 'likely-new') ? 'likely-new' : 'new');
    Object.assign(g, {
      status, statusLabel: STATUSES[status].label, rank: STATUSES[status].rank,
      topic: g.given.topic || top.topic,
      importance: g.given.importance ?? top.importance,
      sections: kept.map((s, i) => ({ ...s, member: ms[i] })),
      related: [...g.related, ...ms.flatMap((m) => m.related)],
      words: [...new Set([g.words, ...ms.map((m) => m.words)].join(' ').split(' '))].join(' '),
      checks: joinChecks(kept.map((s, i) => ({ ...s, member: ms[i] }))),
      aliases: [...new Set(ms.flatMap((m) => `${m.short} ${m.title}`.toLowerCase().match(/[\p{L}\p{N}-]+/gu) || []))].join(' '),
    });
    g.details = details(a.members.map((m) => m.about), g.checks, renderer(where), g.given.checked);
    const parts = a.members.flatMap((m, i) => (m.raw ? [{ id: m.entry.id, label: kept[i].name, n: i + 1, raw: m.raw, marks: m.entry.animation.marks, html: m.entry.animation.lines, caption: m.entry.caption }] : []));
    if (parts.length === 1) {
      g.animation = { ...ms[parts[0].n - 1].animation, of: parts[0].id };
      g.caption ||= parts[0].caption;
    } else if (parts.length) {
      a.merged = merge(parts, { top: parts.some((p) => p.id === top.id) ? top.id : parts[0].id, plan: g.given.merge, ids: g.combines, where });
      g.animation = { ...a.merged.animation, scene: a.merged.scene };
    }
    // Each member's own page keeps its own animation; here its scenes move into the shared one.
    if (a.merged || parts.length === 1) g.sections = g.sections.map((s) => ({ ...s, member: { ...s.member, own: s.member.body, body: moveScenes(s.member.body, (x, y) => (a.merged ? a.merged.move(s.of, x, y) : s.of === parts[0].id ? [x, y] : null)) } }));
    for (const m of ms) gone.add(m.id);
  }
  const shown = all.filter((a) => !gone.has(a.entry.id) && !held.has(a.entry.id));
  const find = new Map(shown.flatMap((a) => [[a.entry.id, a.entry], ...(a.members || []).map((m) => [m.entry.id, a.entry])]));
  // A related link shows on both entries.
  const links = new Map(shown.map((a) => [a.entry, new Set()]));
  for (const { entry: p } of shown) {
    for (const id of p.related) {
      const q = find.get(id) || byId.get(id)?.entry.combines?.map((c) => find.get(c)).find(Boolean);
      if (!q && (held.has(id) || byId.get(id)?.entry.combines)) continue;
      if (!q) throw new Error(`proofs/${p.id}.md: "related" names ${id}, which has no file`);
      if (q !== p) { links.get(p).add(q); links.get(q).add(p); }
    }
  }
  for (const [p, qs] of links) p.links = [...qs].map((q) => ({ id: q.id, title: q.title }));
  return shown;
}

export function compileAll(dir, hold = false) {
  const all = fs
    .readdirSync(dir)
    .filter((f) => f.endsWith('.md') && !f.startsWith('_'))
    .map((f) => compileEntry(path.join(dir, f)));
  const held = new Set(hold ? all.filter((a) => !a.entry.combines && withheld(dir, a.entry.id)).map((a) => a.entry.id) : []);
  return combine(all, held)
    .sort(({ entry: a }, { entry: b }) => (MOST_IMPORTANT_AT === 'top' ? -1 : 1) * (a.importance - b.importance) || a.rank - b.rank || a.id.localeCompare(b.id));
}
