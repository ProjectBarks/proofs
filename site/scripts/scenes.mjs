// Hidden scene markers in a proof, each a comment on its own line:
//   <!-- scene: Two groups -->                          a whole chapter of the animation
//   <!-- scene: For four and four -->                   one sentence of narration, named by a few of its words
//   <!-- scene: Which rankings .. Only two results -->  from the start of one through the end of another
// The marker belongs to the heading or paragraph right after it and holds until the next marker.
// It becomes a data-scene="start end" attribute, in seconds of the animation.

const MARK = /^<!--\s*scene:\s*(.+?)\s*-->[ \t]*$/gm;
const HELD = /^SCENEX(\d+)X$/;
const plain = (s) => String(s).toLowerCase().replace(/\s+/g, ' ').trim();

/** The span [from, to] a marker names, or a string saying why it names none. */
export function resolve(spec, anim) {
  if (!anim) return 'this entry has no animation';
  const chapters = anim.chapters || [], lines = anim.lines || [];
  const find = (words) => {
    const w = plain(words);
    if (!w) return 'a side of ".." is empty';
    const c = chapters.findIndex((ch) => plain(ch.title) === w);
    if (c >= 0) return [chapters[c].time, chapters[c + 1]?.time ?? anim.duration];
    const hits = lines.flatMap((l, i) => (plain(l.text).includes(w) ? [i] : []));
    if (hits.length !== 1) return `"${words}" is no chapter and matches ${hits.length} sentences of narration`;
    return [lines[hits[0]].time, lines[hits[0] + 1]?.time ?? anim.duration];
  };
  const whole = find(spec);
  if (typeof whole !== 'string' || !spec.includes('..')) return whole;
  const ends = spec.split('..').map((s) => find(s.trim()));
  const bad = ends.find((e) => typeof e === 'string');
  if (bad) return bad;
  if (ends.length > 2) return 'a span has two ends';
  return ends[1][0] < ends[0][0] ? 'it ends before it starts' : [ends[0][0], ends[1][1]];
}

/** Takes the markers out of a proof. Markers that name nothing are left out and listed in `lost`. */
export function takeScenes(body, anim) {
  const spans = [], lost = [];
  let text = body.replace(MARK, (_, spec) => {
    const s = resolve(spec, anim);
    if (typeof s === 'string' || !(s[1] - s[0] > 0.2)) { lost.push(`scene "${spec}": ${typeof s === 'string' ? s : 'it is empty'}`); return ''; }
    return `\nSCENEX${spans.push(s) - 1}X\n`;
  });
  const drop = (i, why) => { lost.push(`the scene at ${spans[i][0]}s ${why}`); return ''; };
  // A marker above a heading moves under it. Of two markers at one place the later one counts.
  text = text.replace(/^(SCENEX\d+X)\n+((?:###|####) [^\n]*)(?:\n|$)/gm, '$2\n\n$1\n')
    .replace(/^SCENEX(\d+)X\s*\n(?=SCENEX\d+X$)/gm, (_, i) => drop(i, 'has nothing after it'));
  const tag = (i) => ` data-scene="${spans[i].join(' ')}"`;
  const runin = (h) => h.replace(/^<p>/, '<p class="runin">').replace(/^<p data-scene=/, '<p class="runin" data-scene=');
  return {
    text,
    count: spans.length,
    lost,
    runin,
    /** [attribute for the block itself, the rest of its text] */
    lead(src) {
      const m = src.match(/^\s*(SCENEX\d+X)[ \t]*(?:\n|$)/);
      return m ? [tag(m[1].match(HELD)[1]), src.slice(m[0].length)] : ['', src];
    },
    /** Puts each marker inside a block on what follows it. */
    place(html) {
      if (!spans.length) return html;
      return html.replace(/<p(?: class="runin")?>SCENEX(\d+)X<\/p>\n?(<(\w+))?/g, (_, i, open, el) => {
        if (open && el !== 'hr') return `${open}${tag(i)}`;
        return drop(i, 'has nothing after it') + (open || '');
      });
    },
  };
}

/** The same proof with its scenes moved to where `move` puts them, or without those it drops. */
export const moveScenes = (html, move) => html.replace(/ data-scene="([\d.]+) ([\d.]+)"/g, (_, a, b) => {
  const s = move(Number(a), Number(b));
  return s && s[1] - s[0] > 0.2 ? ` data-scene="${s.join(' ')}"` : '';
});
