"""Shared look and helpers for every proof animation. Scenes start with `from gallery import *`."""
from manimlib import *  # noqa: F401,F403

BG = "#111111"
INK = "#E8E6E1"
DIM = "#8D8B86"
FAINT = "#2E2E2E"
BLUE = "#58C4DD"
GOLD = "#F7D96F"
TEAL = "#5CD0B3"
RED = "#FC6255"
GREEN = "#83C167"
SCALE = 1.15  # videos play at about half size on the page


def P(x, y):
    return np.array([x, y, 0.0])


def math(s, size=48, color=INK, at=None):
    m = Tex(s, font_size=size * SCALE)
    m.set_color(color)
    if at is not None:
        m.move_to(at)
    return m


def words(s, size=40, color=INK, at=None):
    m = TexText(s, font_size=size * SCALE)
    m.set_color(color)
    if at is not None:
        m.move_to(at)
    return m


def row(*parts, buff=0.18, at=None):
    """Lay out mobjects side by side. Use this to mix colors in one formula."""
    g = VGroup(*parts).arrange(RIGHT, buff=buff)
    if at is not None:
        g.move_to(at)
    return g


def cell(w, h, color, at, opacity=1.0, r=0.0):
    m = RoundedRectangle(w, h, r) if r else Rectangle(w, h)
    m.set_stroke(width=0).set_fill(color, opacity)
    return m.move_to(at)


def node(at, color=INK, r=0.1):
    return Dot(at, radius=r, fill_color=color)


def edge(a, b, color=DIM, width=2.5, angle=0.0, opacity=1.0):
    m = ArcBetweenPoints(a, b, angle=angle) if angle else Line(a, b)
    return m.set_stroke(color, width, opacity)


class ProofScene(Scene):
    """Subclass this once per proof and write the animation in build().

    self.chapter("Title")  starts a chapter button
    self.say("Text")       sets the sentence shown above the drawing
    self.poster()          marks the still frame shown before playback
    """

    def setup(self):
        super().setup()
        self._chapters, self._lines = [], []
        self._poster = None
        self._head = None

    def chapter(self, title):
        self._chapters.append({"title": title, "time": round(self.time, 2)})

    def poster(self):
        self._poster = round(self.time, 2)

    def say(self, text, *extra, run_time=0.7):
        """Show a sentence above the drawing. Plain text with $math$."""
        anims = list(extra)
        if self._head is not None:
            anims.append(FadeOut(self._head))
            self._head = None
        if isinstance(text, Mobject):
            if text.get_width() > 13.4:
                text.set_width(13.4)
            self._head = text.move_to(P(0, 3.45))
            anims.append(FadeIn(self._head))
            text = ""
        self._lines.append({"text": text, "time": round(self.time, 2)})
        if anims:
            self.play(*anims, run_time=run_time)
        else:
            self.wait(run_time)

    def construct(self):
        self.build()
        self.wait(3)
        if self._poster is None:
            self.poster()

    def build(self):
        raise NotImplementedError

    def meta(self):
        return {"chapters": self._chapters, "lines": self._lines, "poster": self._poster}
