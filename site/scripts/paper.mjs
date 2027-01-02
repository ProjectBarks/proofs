// Entries drawn from a published paper. Their record of checks holds `paper`: {id, url, author, license, lean, references}.
// The body keeps the paper's own numbering:
//   ### Section 2 | Title        a section; "### Section | Title" has no number
//   ##### 2.1 Title              a subsection, and "###### Title" one below it
//   ### Lemma 2.1 | Name         a statement, followed by its "#### Proof" when it has one
//   ### Proof of Theorem 1.1     a proof that stands apart
//   ### Text                     running text
// Citations such as [3, Section 1] lead to the paper's references.

const MATH = /(\$\$[\s\S]+?\$\$|\$[^$\n]+\$|`[^`\n]*`)/;
const CITE = /(?<!\\)\[(\d+(?:, \d+)*)(?=[,\]])(?![^\]]*\]\()/g;
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;');
const out = (href, text) => `<a href="${href}" target="_blank" rel="noopener noreferrer">${text}</a>`;

// The renderer of an ordinary entry, with citations linked.
export function citing(r, count) {
  const link = (s) => String(s).split(MATH).map((t, i) => (i % 2 ? t : t.replace(CITE, (all, ns) => {
    const l = ns.split(', ');
    return l.every((n) => n >= 1 && n <= count) ? `[${l.map((n) => `[${n}](#ref-${n})`).join(', ')}` : all;
  }))).join('');
  const block = (s) => r.block(link(s))
    .replace(/<ul>(\s*<li>(?:<p>)?\([a-z0-9]{1,4}\) )/g, '<ul class="labelled">$1');
  return { block, inline: (s) => r.inline(link(s)) };
}

// On the front page the references are on the proof's own page.
export const away = (id) => (h) => h.replace(/href="#(ref-\d+)"/g, `href="./${id}/#$1"`);

const runin = (h) => h.replace(/^<p>/, '<p class="runin">');
const proof = (label, h) => `<div class="pf"><span class="pf-title">${label}.</span> ${runin(h)}</div>`;
const cut = (chunk) => {
  const nl = chunk.includes('\n') ? chunk.indexOf('\n') : chunk.length;
  return [chunk.slice(0, nl).trim(), chunk.slice(nl + 1)];
};

export function paperBody(text, r, where) {
  const html = [], parts = [];
  const prose = (s) => (s.trim() ? `<div class="prose">${r.block(s.replace(/^(#{5,6}) /gm, '### '))}</div>` : '');
  const [lead, ...chunks] = text.split(/^### /m);
  if (lead.trim()) html.push(`<div class="blk blk-text">${prose(lead)}</div>`);
  for (const chunk of chunks) {
    const [head, rest] = cut(chunk);
    const at = head.indexOf(' | ');
    const [kind, name] = at < 0 ? [head, ''] : [head.slice(0, at), head.slice(at + 3)];
    const sec = kind.match(/^Section(?: (\w+))?$/), stmt = kind.match(/^([A-Z][a-z]+) (\w+\.\d+)$/);
    if (kind === 'Text') html.push(`<div class="blk blk-text">${prose(rest)}</div>`);
    else if (sec && name) {
      const n = parts.push(`<span>${sec[1] || ''}</span><b>${r.inline(name)}</b>`);
      html.push(`<div class="blk stage-of" data-part="${n}"><h4>${parts[n - 1]}</h4>${prose(rest)}</div>`);
    } else if (stmt) {
      const [said, ...proofs] = rest.split(/^#### /m);
      html.push(`<div class="blk blk-${stmt[1].toLowerCase()}"><div class="stmt"><span class="blk-title">${kind}</span>`
        + `${name ? ` <span class="blk-name">(${r.inline(name)})</span>` : ''}<span class="blk-title">.</span> ${runin(r.block(said))}</div>`
        + proofs.map((p) => { const [label, t] = cut(p); return proof(r.inline(label), r.block(t)); }).join('') + '</div>');
    } else if (/^Proof\b/.test(kind) && !name) html.push(`<div class="blk blk-conclusion">${proof(r.inline(kind), r.block(rest))}</div>`);
    else throw new Error(`${where}: unknown block "### ${head}" in a paper`);
  }
  const contents = parts.length > 1 ? `<nav class="contents" aria-label="Sections of this paper"><ol>${parts.map((t, i) => `<li><button type="button" data-go="${i + 1}">${t}</button></li>`).join('')}</ol></nav>` : '';
  return [contents, ...html].filter(Boolean).join('\n');
}

// Where the paper and its Lean proof are published.
export const paperLinks = (p) => `<section class="part"><h3>Paper</h3><p>${out(p.url, `hexagon:${p.id}`)}, submitted by ${esc(p.author)}, ${esc(p.license)}. `
  + `${out(p.lean, 'The Lean proof')} is at the commit that the paper cites.</p></section>`;
