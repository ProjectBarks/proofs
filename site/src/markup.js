// Markup shared by the build, which writes the page, and the browser.

export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);

const icon = (d) => `<svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true">${d}</svg>`;
const line = (d) => `<svg viewBox="0 0 18 18" width="18" height="18" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.25" stroke-linecap="round" stroke-linejoin="round">${d}</svg>`;
export const ICON = {
  play: icon('<path d="M6 3.5v13l11-6.5z" fill="currentColor"/>'),
  pause: icon('<path d="M5 4h3.5v12H5zM11.5 4H15v12h-3.5z" fill="currentColor"/>'),
  replay: icon('<path d="M4 10a6 6 0 1 0 2-4.5M4 3v3.5h3.5" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"/>'),
  off: icon('<path d="M3 7.5h3l4.5-4v13L6 12.5H3z" fill="currentColor"/><path d="M13.5 7.5l5 5m0-5l-5 5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/>'),
  on: icon('<path d="M3 7.5h3l4.5-4v13L6 12.5H3z" fill="currentColor"/><path d="M13.5 7.2a4 4 0 0 1 0 5.6M16 4.8a7.4 7.4 0 0 1 0 10.4" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/>'),
  arrow: line('<g class="spin"><path d="M9 2.5v13M4.5 11L9 15.5 13.5 11"/></g>'),
  save: line('<path d="M9 2.75v8.5M5.5 7.75 9 11.25l3.5-3.5M3.25 12.5v1.75c0 .55.45 1 1 1h9.5c.55 0 1-.45 1-1V12.5"/>'),
  share: line('<circle cx="13" cy="4.25" r="2"/><circle cx="4.75" cy="9" r="2"/><circle cx="13" cy="13.75" r="2"/><path d="M6.5 8l4.75-2.75M6.5 10l4.75 2.75"/>'),
  done: line('<path d="M3.75 9.5l3.5 3.5 7-8"/>'),
  out: line('<path d="M6 12l6-6M7 6h5v5"/>'),
  back: line('<path d="M15 9H3M7.5 4.5 3 9l4.5 4.5"/>'),
  pin: line('<g class="tilt"><path class="head" d="M6.5 2.75h5l-.75 4.5 2.5 2.75v1h-8.5v-1l2.5-2.75z"/><path d="M9 11v4.5"/></g>'),
  split: line('<rect x="2" y="3.5" width="14" height="11" rx="1.5"/><path d="M9 3.5v11"/>'),
  float: line('<rect x="2" y="3.5" width="14" height="11" rx="1.5"/><rect x="8.5" y="8.5" width="5" height="3.5" rx=".5" fill="currentColor" stroke="none"/>'),
};

// Both labels share one cell; the button's aria-expanded picks which shows.
export const toggle = (logged, parts) => `<span class="swap"><span>${logged ? 'Show our version' : 'Read the proof'}</span><span>${logged ? 'Hide our version' : 'Hide the proof'}</span></span>`
  + `<span class="meta">${parts ? `${parts} parts` : ''}</span>${ICON.arrow}`;

export const keep = `<button type="button" class="tool keep" aria-pressed="false" title="Keep this animation in view while you read the proof" disabled>${ICON.pin}<span>Keep in view</span></button>`;
export const dockTools = `<button type="button" class="tool" data-to="split">${ICON.split}<span>Side by side</span></button><button type="button" class="tool" data-to="float">${ICON.float}<span>Float</span></button>`
  + `<button type="button" class="tool on" data-to="off" aria-label="Unpin the animation" title="Unpin the animation">${ICON.pin}</button>`;

// Topic groups in the given order, most important entry first. Unknown topics come last.
export function byTopic(items, topics) {
  const names = [...new Set([...topics, ...items.map((p) => p.topic)])];
  return names.map((t) => [t, items.filter((p) => p.topic === t).sort((a, b) => b.importance - a.importance)]).filter(([, g]) => g.length);
}

const GLASS = '<svg width="16" height="16" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" aria-hidden="true"><circle cx="8.5" cy="8.5" r="5.5"/><path d="M12.5 12.5L17 17"/></svg>';
export const railMarkup = (n) => `<nav class="rail" aria-label="Jump to a proof"${n < 2 ? ' hidden' : ''}><button type="button" class="ticks" aria-label="Jump to a proof" aria-controls="rail-panel" aria-expanded="false">${'<i aria-current="location"></i>'.repeat(Math.min(n, 1))}${'<i></i>'.repeat(Math.max(n - 1, 0))}</button>
    <div class="rail-panel" id="rail-panel">
      <label class="find">${GLASS}<input type="text" role="combobox" aria-label="Search proofs" aria-controls="rail-list" aria-expanded="false" aria-autocomplete="list" autocomplete="off" spellcheck="false" enterkeyhint="go"><span class="count" aria-live="polite"></span></label>
      <div class="rail-list" id="rail-list"></div>
    </div></nav>`;
