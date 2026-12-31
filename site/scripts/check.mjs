import fs from 'node:fs';
import path from 'node:path';
import { detailsMarkup } from './checks.mjs';
import { compileAll } from './compile.mjs';
import { decode } from '../src/player.js';
import { compose, readMarks } from '../src/score.js';

let bad = 0;
const sound = (notes) => notes.length && !notes.some((n) => !(n.t >= 0 && n.m > 20 && n.m < 110 && n.g > 0 && Math.abs(n.pan) <= 1));
const fail = (m) => { bad++; console.error(`error: ${m}`); };
try {
  const marks = new Map();
  const all = compileAll('proofs').sort((a, b) => a.entry.rediscovered - b.entry.rediscovered);
  for (const { entry, stale, noTopic, lost = [], members = [], merged } of all.flatMap((a) => [a, ...(a.members || [])])) {
    marks.set(entry.id, entry.animation?.marks);
    for (const l of lost) console.warn(`warning: ${entry.id} leaves out ${l}`);
    if (noTopic) console.warn(`warning: ${entry.id} needs a "topic" and is listed under Other`);
    if (stale) fail(`${entry.id}: animation is out of date. Run: npm run render -- ${entry.id}`);
    if (!entry.rediscovered && (!entry.background || !entry.question)) console.warn(`warning: ${entry.id} needs "## Background" and "## Question" sections`);
    const text = [entry.background, entry.question, entry.statement, ...entry.sections.map((s) => s.label + s.html), entry.body].join(' ').replace(/<annotation[\s\S]*?<\/annotation>/g, '').replace(/<[^>]+>/g, '');
    if (/\$|MATHX\d/.test(text)) fail(`${entry.id}: unrendered math`);
    if (!members.length) {
      if (!entry.checks && fs.existsSync('checks')) console.warn(`warning: ${entry.id} has no checks/${entry.id}.json`);
      for (const e of entry.checks?.errors || []) fail(`checks/${entry.id}.json: ${e}`);
    }
    if (/\$|MATHX\d/.test(detailsMarkup(entry.details).replace(/<annotation[\s\S]*?<\/annotation>/g, '').replace(/<[^>]+>/g, ''))) fail(`${entry.id}: unrendered math in its references or checks`);
    const what = members.length ? `, combines ${members.map((m) => m.entry.id).join(' and ')}${merged ? `, one animation of ${entry.animation.chapters.length} chapters` : ''}` : entry.animation ? `, ${entry.animation.chapters.length} chapters` : entry.rediscovered ? '' : ', no animation';
    console.log(`ok  ${entry.id}  (importance ${entry.importance}, ${entry.statusLabel}${what}${entry.sections.length && !members.length ? `, ${entry.sections.length} sections` : ''})`);
    if (merged) {
      const { cues, finale, notes } = compose(decode(merged.scene));
      if (!sound(notes)) fail(`${entry.id}: could not make sound for the merged scene`);
      for (const d of merged.dropped) console.log(`    ${entry.id} leaves out "${d}" in its merged animation`);
      for (const m of merged.maybe) console.warn(`warning: ${entry.id}: ${m}. Choose with "merge" in its front matter.`);
      const at = [0, ...cues.filter((c) => c.kind !== 'fail').map((c) => c.t), finale, merged.scene.duration].sort((p, q) => p - q).map((t) => Math.round(t / 0.75));
      at.forEach((t, i) => { if (i && t - at[i - 1] > (i === 1 ? 20 : 35)) console.warn(`warning: ${entry.id}: no reward from ${at[i - 1]}s to ${t}s of the merged animation`); });
    }
  }
  for (const f of fs.existsSync('animations') ? fs.readdirSync('animations') : []) {
    const id = path.parse(f).name;
    if (!marks.has(id)) fail(`animations/${f} belongs to no proof`);
    const scene = decode(JSON.parse(fs.readFileSync(path.join('animations', f), 'utf8')));
    scene.marks = marks.get(id);
    const read = readMarks(scene, scene.marks);
    for (const e of read.errors) fail(`${id}: ${e}`);
    if (!read.errors.length && !read.marks.some((m) => m.kind === 'finale')) fail(`${id} needs "sound" marks with a finale. See: npm run steps -- ${id}`);
    const { notes, cues, finale } = compose(scene);
    if (scene.marks && cues.length < read.marks.filter((m) => m.kind !== 'finale').length) console.warn(`warning: ${id} has sound marks too close together or to the finale. See: npm run steps -- ${id}`);
    if (scene.marks && !read.errors.length) {
      // Waits between rewards, in seconds of playback.
      const at = [...cues.filter((c) => c.kind !== 'fail').map((c) => c.t), finale].sort((p, q) => p - q).map((t) => Math.round(t / 0.75));
      const see = ` See: npm run steps -- ${id}`;
      if (at[0] > 20) fail(`${id}: first reward comes at ${at[0]}s. Add a "small" mark in the first 20s.${see}`);
      [...at, Math.round(scene.duration / 0.75)].forEach((t, i, all) => { if (i && t - all[i - 1] > 35) fail(`${id}: no reward from ${all[i - 1]}s to ${t}s. Add a "small" mark between.${see}`); });
      if (cues.some((c) => c.kind === 'payoff' || c.kind === 'connect') && !cues.some((c) => c.kind === 'big')) fail(`${id}: needs a "big" mark on its turning point.${see}`);
    }
    if (!sound(notes)) fail(`animations/${f}: could not make sound for this scene`);
  }
} catch (e) {
  fail(e.message);
}
process.exit(bad ? 1 : 0);
