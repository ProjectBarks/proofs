// List the steps of a scene, to write its "sound" marks: npm run steps -- <id>
import fs from 'node:fs';
import { compileEntry } from './compile.mjs';
import { decode } from '../src/player.js';
import { compose, steps } from '../src/score.js';

const id = process.argv[2];
if (!id || !fs.existsSync(`animations/${id}.json`)) { console.error('usage: npm run steps -- <id of a recorded scene>'); process.exit(1); }
const scene = decode(JSON.parse(fs.readFileSync(`animations/${id}.json`, 'utf8')));
scene.marks = compileEntry(`proofs/${id}.md`).entry.animation.marks;
const { cues, finale } = compose(scene);
const all = [...cues, { kind: 'finale', t: finale }];
const clock = (s) => `${Math.floor(s / 0.75 / 60)}:${String(Math.floor((s / 0.75) % 60)).padStart(2, '0')}`;
for (const l of steps(scene)) {
  const still = !l.beats.length && all.find((c) => c.t >= l.time && c.t < l.time + 0.5 && !l.all.some((b) => c.t >= b.t && c.t <= b.t + b.span));
  console.log(`\n${l.text}`);
  if (!l.beats.length) console.log(`  ${'(none)'.padEnd(7)} ${clock(l.time).padStart(5)}  nothing moves; mark it without an offset${still ? `   <- ${still.kind}` : ''}`);
  for (const b of l.all) {
    const kinds = {};
    for (const e of b.evs) kinds[e.kind] = (kinds[e.kind] || 0) + 1;
    const cue = all.find((c) => c.t >= b.t && c.t <= b.t + b.span);
    const off = `+${+(b.t - l.time).toFixed(2)}`;
    console.log(`  ${off.padEnd(7)} ${clock(b.t).padStart(5)}  ${Object.entries(kinds).map(([k, n]) => `${k} ${n}`).join(', ')}${cue ? `   <- ${cue.kind}` : ''}`);
  }
}
