/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Fried.NormalForm.Fill
public import Fried.Growth.LWalk

/-! Two self-maps of a surface glued from squares whose lifts induce the same action on the
deck group are homotopic, provided the universal cover fills cubes. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj Lifts push
  push_spec continuous_pr)

noncomputable section

/-! ### Equivariant choices -/

section Equiv
variable {S : Surface}

/-- The deck transformation carrying the chosen point over `pr u` to `u`. -/
def trn (u : Cov S) : Deck S := (exists_smul (pr_above (pr u))).choose

lemma trn_smul (u : Cov S) : trn u • above (pr u) = u := (exists_smul (pr_above (pr u))).choose_spec

lemma trn_mul (γ : Deck S) (u : Cov S) : trn (γ • u) = γ * trn u :=
  smul_inj (u := above (pr u)) (by rw [mul_smul, trn_smul]; exact trn_smul _)

/-- Two lifts inducing the same action `φ` on the deck group. -/
structure Pair (S : Surface) where
  F : C(Cov S, Cov S)
  F' : C(Cov S, Cov S)
  φ : Deck S → Deck S
  act : ∀ (γ : Deck S) u, F (γ • u) = φ γ • F u
  act' : ∀ (γ : Deck S) u, F' (γ • u) = φ γ • F' u
  fills : FillsCubes (Cov S)

namespace Pair
variable (M : Pair S)

lemma φ_mul (γ δ : Deck S) : M.φ (γ * δ) = M.φ γ * M.φ δ := by
  let u : Cov S := above (Invariance.base S)
  exact smul_inj (u := M.F u) (by rw [← M.act, mul_smul, mul_smul, M.act, M.act])

/-- An equivariant choice of paths from `F u` to `F' u`. -/
def cpath (u : Cov S) (r : ℝ) : Cov S :=
  M.φ (trn u) • (PathConnectedSpace.somePath (M.F (above (pr u))) (M.F' (above (pr u)))).extend r

@[fun_prop] lemma continuous_cpath (u : Cov S) : Continuous (M.cpath u) := by
  unfold cpath; fun_prop

lemma cpath_smul (γ : Deck S) (u : Cov S) (r : ℝ) : M.cpath (γ • u) r = M.φ γ • M.cpath u r := by
  rw [cpath, cpath, trn_mul, φ_mul, mul_smul]; rfl

lemma cpath0 (u : Cov S) : M.cpath u 0 = M.F u := by
  rw [cpath, Path.extend_zero, ← M.act, trn_smul]

lemma cpath1 (u : Cov S) : M.cpath u 1 = M.F' u := by
  rw [cpath, Path.extend_one, ← M.act', trn_smul]

end Pair
end Equiv

/-! ### Edges -/

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

lemma rev_ne (e : Ed Q) : rev G e ≠ e := by
  obtain ⟨d, x⟩ := e
  intro h
  have h' : halfTurn ((fwd G (!d)).symm x) = x := congrArg Prod.snd h
  refine fwd_ne (G := G) (!d) (halfTurn x) ?_
  rw [halfTurn_halfTurn]; nth_rw 1 [← h']; rw [halfTurn_halfTurn, Equiv.apply_symm_apply]

/-- A chosen orientation of each edge. -/
def can (G : HalfGluing A B Q) (e : Ed Q) : Ed Q := have : Nonempty (Ed Q) := ⟨e⟩
  Classical.epsilon fun e' => e' ∈ ({e, rev G e} : Set (Ed Q))

lemma can_rev (e : Ed Q) : can G (rev G e) = can G e := by
  rw [can, can, rev_rev, pair_comm]

lemma can_cases (e : Ed Q) : can G e = e ∨ can G e = rev G e :=
  have : Nonempty (Ed Q) := ⟨e⟩
  Classical.epsilon_spec (p := fun e' => e' ∈ ({e, rev G e} : Set (Ed Q))) ⟨e, Or.inl rfl⟩

lemma can_rev_iff (e : Ed Q) : can G (rev G e) = rev G e ↔ ¬ can G e = e := by
  rw [can_rev]
  rcases can_cases (G := G) e with h | h <;> rw [h]
  · simp [(rev_ne (G := G) e).symm]
  · simp [rev_ne (G := G) e]

/-- The point at `u` on the bottom edge of `T` along `d`. -/
def ept (d : Bool) (T : Tile R) (u : ℝ) : Cov S := T.f (sw d (u, 0))
@[fun_prop] lemma continuous_ept (d : Bool) (T : Tile R) : Continuous (ept d T) := by
  unfold ept; fun_prop
lemma ept_smul (d : Bool) (γ : Deck S) (T : Tile R) (u : ℝ) : ept d (T.smul γ) u = γ • ept d T u := rfl

lemma rv_rv (d : Bool) (T : Tile R) : (T.rv d).rv d = T :=
  Tile.ext' (by rw [rv_x, rv_x]; exact congrArg Prod.snd (rev_rev (G := G) (d, T.x)))
    (p := sw d (0, 0)) (by rw [rv_f d _ mem01, rv_f d _ (one_sub_mem mem01)]; simp)

lemma rv_smul (d : Bool) (γ : Deck S) (T : Tile R) : (T.smul γ).rv d = (T.rv d).smul γ :=
  Tile.ext' (by rw [smul_x, rv_x, rv_x]; rfl) (p := sw d (0, 0))
    (by rw [rv_f d _ mem01, smul_f, smul_f, rv_f d _ mem01])

lemma rv_nx (d : Bool) (T : Tile R) : (T.nx (!d)).rv d = T.turn := by
  cases d
  · change T.up.down.turn = _; rw [down, ← up_turn T, turn_turn]
  · change T.right.left.turn = _; rw [left, ← right_turn T, turn_turn]

lemma ed_rv (d : Bool) (T : Tile R) : ((d, (T.rv d).x) : Ed Q) = rev G (d, T.x) := by rw [rv_x]; rfl

variable (R) in
/-- A chosen tile over each oriented cell. -/
def tl (x : Fr Q) : Tile R := Tile.mk' x mem00 (above _) (pr_above _)
@[simp] lemma tl_x (x : Fr Q) : (tl R x).x = x := mk'_x _ _ _ _

lemma exists_trt (T : Tile R) : ∃ γ : Deck S, (tl R T.x).smul γ = T := by
  obtain ⟨γ, hγ⟩ := exists_smul (u := (tl R T.x).f 0) (v := T.f 0) (by rw [Tile.proj, Tile.proj, tl_x])
  exact ⟨γ, Tile.ext' (tl_x _) hγ⟩

def trt (T : Tile R) : Deck S := (exists_trt T).choose
lemma trt_smul (T : Tile R) : (tl R T.x).smul (trt T) = T := (exists_trt T).choose_spec
lemma trt_mul (γ : Deck S) (T : Tile R) : trt (T.smul γ) = γ * trt T := by
  refine smul_inj (u := (tl R T.x).f 0) ?_
  have h1 := congrArg (fun T : Tile R => T.f 0) (trt_smul (T.smul γ))
  have h2 := congrArg (fun T : Tile R => T.f 0) (trt_smul T)
  simp only [smul_f, smul_x] at h1 h2
  rw [h1, mul_smul, h2]

namespace Pair
variable (M : Pair S)

/-- `E` is a homotopy along the edge `c` from `F` to `F'` between the chosen paths. -/
structure IsEdge (c : ℝ → Cov S) (E : ℝ → ℝ → Cov S) : Prop where
  cont : Continuous fun z : ℝ × ℝ => E z.1 z.2
  bot : ∀ u ∈ Icc (0 : ℝ) 1, E 0 u = M.F (c u)
  top : ∀ u ∈ Icc (0 : ℝ) 1, E 1 u = M.F' (c u)
  lft : ∀ r ∈ Icc (0 : ℝ) 1, E r 0 = M.cpath (c 0) r
  rgt : ∀ r ∈ Icc (0 : ℝ) 1, E r 1 = M.cpath (c 1) r

lemma exists_edge {c : ℝ → Cov S} (hc : Continuous c) : ∃ E, M.IsEdge c E := by
  obtain ⟨E, cE, hE⟩ := fill_sq (bot := fun u => M.F (c u)) (top := fun u => M.F' (c u))
    (by fun_prop) (by fun_prop) (M.continuous_cpath (c 0)) (M.continuous_cpath (c 1))
    (M.cpath0 _).symm (M.cpath0 _).symm (M.cpath1 _) (M.cpath1 _).symm
  exact ⟨fun r u => E u r, cE.comp continuous_swap, fun u hu => (hE u hu).1,
    fun u hu => (hE u hu).2.1, fun r hr => (hE r hr).2.2.1, fun r hr => (hE r hr).2.2.2⟩

variable {M}

lemma IsEdge.map {c : ℝ → Cov S} {E : ℝ → ℝ → Cov S} (h : M.IsEdge c E) (γ : Deck S) :
    M.IsEdge (fun u => γ • c u) fun r u => M.φ γ • E r u := by
  have := h.cont
  exact ⟨by fun_prop, fun u hu => by rw [h.bot u hu, M.act], fun u hu => by rw [h.top u hu, M.act'],
    fun r hr => by rw [h.lft r hr, cpath_smul], fun r hr => by rw [h.rgt r hr, cpath_smul]⟩

lemma IsEdge.rev {c : ℝ → Cov S} {E : ℝ → ℝ → Cov S} (h : M.IsEdge c E) :
    M.IsEdge (fun u => c (1 - u)) fun r u => E r (1 - u) := by
  have := h.cont
  exact ⟨by fun_prop, fun u hu => h.bot _ (one_sub_mem hu), fun u hu => h.top _ (one_sub_mem hu),
    fun r hr => by simpa using h.rgt r hr, fun r hr => by simpa using h.lft r hr⟩

lemma IsEdge.congr {c c' : ℝ → Cov S} {E : ℝ → ℝ → Cov S} (h : M.IsEdge c E)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, c u = c' u) : M.IsEdge c' E :=
  ⟨h.cont, fun u hu => hc u hu ▸ h.bot u hu, fun u hu => hc u hu ▸ h.top u hu,
    fun r hr => hc 0 mem01 ▸ h.lft r hr, fun r hr => hc 1 mem11 ▸ h.rgt r hr⟩

variable (M)

/-- The homotopy chosen for the edge `e` on its chosen tile. -/
def edge0 (e : Ed Q) : ℝ → ℝ → Cov S := (M.exists_edge (continuous_ept e.1 (tl R e.2))).choose

lemma isEdge0 (e : Ed Q) : M.IsEdge (ept e.1 (tl R e.2)) (M.edge0 (R := R) e) :=
  (M.exists_edge (continuous_ept e.1 (tl R e.2))).choose_spec

def edge1 (d : Bool) (T : Tile R) (r u : ℝ) : Cov S := M.φ (trt T) • M.edge0 (R := R) (d, T.x) r u

lemma isEdge1 (d : Bool) (T : Tile R) : M.IsEdge (ept d T) (M.edge1 d T) :=
  ((M.isEdge0 (R := R) (d, T.x)).map (trt T)).congr fun u _ =>
    congrArg (fun T => ept d T u) (trt_smul T)

lemma edge1_smul (d : Bool) (γ : Deck S) (T : Tile R) (r u : ℝ) :
    M.edge1 d (T.smul γ) r u = M.φ γ • M.edge1 d T r u := by
  rw [edge1, edge1, trt_mul, φ_mul, mul_smul]; rfl

open Classical in
/-- The equivariant homotopy along the bottom edge of `T` in direction `d`. -/
def edge (d : Bool) (T : Tile R) (r u : ℝ) : Cov S :=
  if can G (d, T.x) = (d, T.x) then M.edge1 d T r u else M.edge1 d (T.rv d) r (1 - u)

lemma isEdge (d : Bool) (T : Tile R) : M.IsEdge (ept d T) (M.edge d T) := by
  unfold edge; split_ifs
  · exact M.isEdge1 d T
  · exact (M.isEdge1 d (T.rv d)).rev.congr fun u hu => by
      rw [ept, rv_f d T (one_sub_mem hu), sub_sub_cancel]; rfl

lemma edge_smul (d : Bool) (γ : Deck S) (T : Tile R) (r u : ℝ) :
    M.edge d (T.smul γ) r u = M.φ γ • M.edge d T r u := by
  unfold edge; rw [smul_x]; split_ifs
  · exact M.edge1_smul d γ T r u
  · rw [rv_smul, edge1_smul]

lemma edge_rv (d : Bool) (T : Tile R) (r u : ℝ) : M.edge d (T.rv d) r u = M.edge d T r (1 - u) := by
  unfold edge
  by_cases h : can G (d, T.x) = (d, T.x)
  · rw [ite_eq_right (by rw [ed_rv, can_rev_iff]; exact not_not.2 h), ite_eq_left h, rv_rv]
  · rw [ite_eq_left (by rw [ed_rv, can_rev_iff]; exact h), ite_eq_right h, sub_sub_cancel]

/-! ### Walls -/

/-- The homotopy on the far edge of `T` in direction `d`. -/
def far (d : Bool) (T : Tile R) : ℝ → ℝ → Cov S := M.edge d (T.nx (!d))

lemma isFar (d : Bool) (T : Tile R) : M.IsEdge (fun u => T.f (sw d (u, 1))) (M.far d T) :=
  (M.isEdge d _).congr fun u hu => by
    cases d; exacts [(T.f_up hu).symm, (T.f_right hu).symm]

open Classical in
/-- The homotopy on the boundary of `T`. -/
def wall (T : Tile R) (r : ℝ) (p : Plane) : Cov S :=
  if p.2 = 0 then M.edge false T r p.1 else if p.2 = 1 then M.far false T r p.1
  else if p.1 = 0 then M.edge true T r p.2 else M.far true T r p.2

variable {M}

lemma wall_b (T : Tile R) (r u : ℝ) : M.wall T r (u, 0) = M.edge false T r u := by simp [wall]
lemma wall_t (T : Tile R) (r u : ℝ) : M.wall T r (u, 1) = M.far false T r u := by simp [wall]
lemma wall_l (T : Tile R) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    M.wall T r (0, u) = M.edge true T r u := by
  by_cases h : u = 0
  · subst h; rw [wall_b, (M.isEdge false T).lft r hr, (M.isEdge true T).lft r hr]; rfl
  by_cases h' : u = 1
  · subst h'; rw [wall_t, (M.isFar false T).lft r hr, (M.isEdge true T).rgt r hr]; rfl
  simp [wall, h, h']
lemma wall_r (T : Tile R) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    M.wall T r (1, u) = M.far true T r u := by
  by_cases h : u = 0
  · subst h; rw [wall_b, (M.isEdge false T).rgt r hr, (M.isFar true T).lft r hr]; rfl
  by_cases h' : u = 1
  · subst h'; rw [wall_t, (M.isFar false T).rgt r hr, (M.isFar true T).rgt r hr]; rfl
  simp [wall, h, h']

lemma bdy_cases {p : Plane} (hp : p ∈ unitSq) (hb : bdy p) :
    (∃ u ∈ Icc (0 : ℝ) 1, p = (u, 0)) ∨ (∃ u ∈ Icc (0 : ℝ) 1, p = (u, 1)) ∨
    (∃ u ∈ Icc (0 : ℝ) 1, p = (0, u)) ∨ (∃ u ∈ Icc (0 : ℝ) 1, p = (1, u)) := by
  obtain ⟨x, y⟩ := p
  rcases hb with h | h | h | h <;> dsimp only at h <;> subst h
  exacts [.inr (.inr (.inl ⟨y, hp.2, rfl⟩)), .inr (.inr (.inr ⟨y, hp.2, rfl⟩)),
    .inl ⟨x, hp.1, rfl⟩, .inr (.inl ⟨x, hp.1, rfl⟩)]

variable (M)

lemma continuousOn_wall (T : Tile R) : ContinuousOn (fun z : ℝ × Plane => M.wall T z.1 z.2)
    {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ unitSq ∧ bdy z.2} := by
  let D : Set (ℝ × Plane) := Icc 0 1 ×ˢ unitSq
  have cD : IsClosed D := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  let A : Fin 4 → Set (ℝ × Plane) := ![{z ∈ D | z.2.2 = 0}, {z ∈ D | z.2.2 = 1},
    {z ∈ D | z.2.1 = 0}, {z ∈ D | z.2.1 = 1}]
  have hsub : {z : ℝ × Plane | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ unitSq ∧ bdy z.2} ⊆ ⋃ i, A i := by
    rintro z ⟨h1, h2, h | h | h | h⟩
    exacts [mem_iUnion.2 ⟨2, ⟨h1, h2⟩, h⟩, mem_iUnion.2 ⟨3, ⟨h1, h2⟩, h⟩,
      mem_iUnion.2 ⟨0, ⟨h1, h2⟩, h⟩, mem_iUnion.2 ⟨1, ⟨h1, h2⟩, h⟩]
  refine (continuousOn_iUnion_fin A (fun i => ?_) fun i => ?_).mono hsub
  · fin_cases i <;> exact cD.inter (isClosed_eq (by fun_prop) continuous_const)
  · fin_cases i
    · have := (M.isEdge false T).cont.comp (show Continuous fun z : ℝ × Plane => (z.1, z.2.1) by fun_prop)
      exact this.continuousOn.congr fun ⟨r, x, y⟩ ⟨_, h⟩ => by
        dsimp only at h; subst h; exact wall_b T r x
    · have := (M.isFar false T).cont.comp (show Continuous fun z : ℝ × Plane => (z.1, z.2.1) by fun_prop)
      exact this.continuousOn.congr fun ⟨r, x, y⟩ ⟨_, h⟩ => by
        dsimp only at h; subst h; exact wall_t T r x
    · have := (M.isEdge true T).cont.comp (show Continuous fun z : ℝ × Plane => (z.1, z.2.2) by fun_prop)
      exact this.continuousOn.congr fun ⟨r, x, y⟩ ⟨hz, h⟩ => by
        dsimp only at h; subst h; exact wall_l T hz.1 hz.2.2
    · have := (M.isFar true T).cont.comp (show Continuous fun z : ℝ × Plane => (z.1, z.2.2) by fun_prop)
      exact this.continuousOn.congr fun ⟨r, x, y⟩ ⟨hz, h⟩ => by
        dsimp only at h; subst h; exact wall_r T hz.1 hz.2.2

lemma wall01 (T : Tile R) {p : Plane} (hp : p ∈ unitSq) (hb : bdy p) :
    M.wall T 0 p = M.F (T.f p) ∧ M.wall T 1 p = M.F' (T.f p) := by
  rcases bdy_cases hp hb with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [wall_b, wall_b]; exact ⟨(M.isEdge false T).bot u hu, (M.isEdge false T).top u hu⟩
  · rw [wall_t, wall_t]; exact ⟨(M.isFar false T).bot u hu, (M.isFar false T).top u hu⟩
  · rw [wall_l T mem01 hu, wall_l T mem11 hu]
    exact ⟨(M.isEdge true T).bot u hu, (M.isEdge true T).top u hu⟩
  · rw [wall_r T mem01 hu, wall_r T mem11 hu]
    exact ⟨(M.isFar true T).bot u hu, (M.isFar true T).top u hu⟩

lemma wall_smul (γ : Deck S) (T : Tile R) (r : ℝ) (p : Plane) :
    M.wall (T.smul γ) r p = M.φ γ • M.wall T r p := by
  unfold wall; split_ifs
  · exact M.edge_smul _ γ T r _
  · rw [far, far, show (T.smul γ).nx (!false) = (T.nx (!false)).smul γ from up_smul γ T, edge_smul]
  · exact M.edge_smul _ γ T r _
  · rw [far, far, show (T.smul γ).nx (!true) = (T.nx (!true)).smul γ from right_smul γ T, edge_smul]

lemma edge_turn (d : Bool) (T : Tile R) (r u : ℝ) : M.edge d T.turn r u = M.far d T r (1 - u) := by
  rw [← rv_nx, edge_rv]; rfl

lemma far_turn (d : Bool) (T : Tile R) (r u : ℝ) : M.far d T.turn r u = M.edge d T r (1 - u) := by
  have := M.edge_turn d T.turn r (1 - u)
  rw [turn_turn, sub_sub_cancel] at this; exact this.symm

lemma wall_turn (T : Tile R) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : Plane} (hp : p ∈ unitSq)
    (hb : bdy p) : M.wall T.turn r (turnPt p) = M.wall T r p := by
  rcases bdy_cases hp hb with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [show turnPt (u, 0) = (1 - u, 1) by simp [turnPt], wall_t, wall_b, far_turn, sub_sub_cancel]
  · rw [show turnPt (u, 1) = (1 - u, 0) by simp [turnPt], wall_b, wall_t, edge_turn, sub_sub_cancel]
  · rw [show turnPt (0, u) = (1, 1 - u) by simp [turnPt], wall_r _ hr (one_sub_mem hu),
      wall_l _ hr hu, far_turn, sub_sub_cancel]
  · rw [show turnPt (1, u) = (0, 1 - u) by simp [turnPt], wall_l _ hr (one_sub_mem hu),
      wall_r _ hr hu, edge_turn, sub_sub_cancel]

/-! ### Faces -/

variable (R)

lemma exists_face (q : Q) : ∃ C : ℝ → Plane → Cov S, (Continuous fun z : ℝ × Plane => C z.1 z.2) ∧
    (∀ p ∈ unitSq, C 0 p = M.F ((tile0 R q).f p) ∧ C 1 p = M.F' ((tile0 R q).f p)) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSq, bdy p → C r p = M.wall (tile0 R q) r p :=
  fill_cube M.fills (M.F.continuous.comp (tile0 R q).cont) (M.F'.continuous.comp (tile0 R q).cont)
    (M.continuousOn_wall _) (fun _ hp hb => (M.wall01 _ hp hb).1) fun _ hp hb => (M.wall01 _ hp hb).2

def face (q : Q) : ℝ → Plane → Cov S := (M.exists_face R q).choose

/-- The homotopy on the boundary of every tile, projected to the surface. -/
def wallS (x : Fr Q) (p : Plane) (r : ℝ) : S := pr (M.wall (tl R x) (cl r) p)

variable {R}

lemma wallS_eq (T : Tile R) {p : Plane} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    M.wallS R T.x p r = pr (M.wall T r p) := by
  conv_rhs => rw [← trt_smul T]
  rw [wall_smul, pr_smul, wallS, cl_eq hr]

open Classical in
lemma inv_wallS : Inv G fun x p => if bdy p then M.wallS R x p else fun _ => R.pt x p := by
  classical
  refine ⟨fun x p hp => ?_, fun x y hy => ?_, fun x s hs => ?_⟩
  · have hb : bdy (turnPt p) ↔ bdy p := by
      simp only [bdy, turnPt, sub_eq_zero, sub_eq_self]; tauto
    by_cases h : bdy p
    · simp only [hb, h, ite_true]
      funext r
      have := M.wallS_eq (tl R x).turn (p := turnPt p) (cl_mem r)
      rw [turn_x, tl_x] at this
      rw [show M.wallS R (halfTurn x) (turnPt p) r = M.wallS R (halfTurn x) (turnPt p) (cl r) by
        rw [wallS, wallS, cl_eq (cl_mem r)], this, wall_turn M _ (cl_mem r) hp h]; rfl
    · simp only [hb, h, ite_false]
      rw [← P_false, P_turn]; rfl
  · have h1 : bdy (1, y) := .inr (.inl rfl)
    have h0 : bdy (0, y) := .inl rfl
    simp only [h1, h0, ite_true]
    funext r
    have := M.wallS_eq (tl R x).right (p := (0, y)) (cl_mem r)
    rw [right_x, tl_x] at this
    rw [show M.wallS R (G.right x) (0, y) r = M.wallS R (G.right x) (0, y) (cl r) by
      rw [wallS, wallS, cl_eq (cl_mem r)], this, wall_l _ (cl_mem r) hy, wallS,
      wall_r _ (cl_mem r) hy]; rfl
  · have h1 : bdy (s, 1) := .inr (.inr (.inr rfl))
    have h0 : bdy (s, 0) := .inr (.inr (.inl rfl))
    simp only [h1, h0, ite_true]
    funext r
    have := M.wallS_eq (tl R x).up (p := (s, 0)) (cl_mem r)
    rw [up_x, tl_x] at this
    rw [show M.wallS R (G.up x) (s, 0) r = M.wallS R (G.up x) (s, 0) (cl r) by
      rw [wallS, wallS, cl_eq (cl_mem r)], this, wall_b, wallS, wall_t]; rfl

lemma face_eq {q q' : Q} {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq)
    (h : R.cell q p = R.cell q' p') {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    pr (M.face R q r p) = pr (M.face R q' r p') := by
  classical
  by_cases hb : bdy p
  · have e := Inv.eq (R := R) (M.inv_wallS (R := R)) (x := (q, false)) (y := (q', false)) hp hp' h
    have k : ∀ q p, p ∈ unitSq → bdy p → pr (M.face R q r p) = M.wallS R (q, false) p r :=
      fun q p hp hb => by
        rw [face, (M.exists_face R q).choose_spec.2.2 r hr p hp hb]
        have := M.wallS_eq (tile0 R q) (p := p) hr
        rw [show (tile0 R q).x = (q, false) from mk'_x _ _ _ _] at this
        exact this.symm
    by_cases hb' : bdy p'
    · simp only [hb, hb', ite_true] at e
      rw [k q p hp hb, k q' p' hp' hb', e]
    · exfalso
      have := (mids_P R false (q, false) hp).symm.trans
        ((show P R false (q, false) p = P R false (q', false) p' from h) ▸ mids_P R false _ hp')
      simp only [Prod.mk.injEq] at this
      have o : ∀ t ∈ Icc (0 : ℝ) 1, mid t = 1 / 2 → t = 0 ∨ t = 1 := fun t ht hm => by
        by_contra hc; push Not at hc
        exact (mid_lt.2 ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩).ne hm
      apply hb'
      rcases hb with e | e | e | e <;> rw [e] at this <;> simp only [mid_zero, mid_one] at this
      · rcases o _ hp'.1 this.1.symm with e | e; exacts [.inl e, .inr (.inl e)]
      · rcases o _ hp'.1 this.1.symm with e | e; exacts [.inl e, .inr (.inl e)]
      · rcases o _ hp'.2 this.2.symm with e | e; exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e))]
      · rcases o _ hp'.2 this.2.symm with e | e; exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e))]
  · have o : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → t ≠ 1 → t ∈ Ioo (0 : ℝ) 1 := fun t ht a b =>
      ⟨lt_of_le_of_ne ht.1 a.symm, lt_of_le_of_ne ht.2 b⟩
    simp only [bdy, not_or] at hb
    have ho : p ∈ openSq := ⟨o _ hp.1 hb.1 hb.2.1, o _ hp.2 hb.2.2.1 hb.2.2.2⟩
    rcases eq_of_P_eq_open (R := R) false (x := (q, false)) (y := (q', false)) ho hp' h with
      ⟨e, rfl⟩ | ⟨e, -⟩
    · obtain rfl : q' = q := congrArg Prod.fst e; rfl
    · simp [halfTurn] at e

/-- The homotopy on the surface. -/
def hom (z : unitInterval × S) : S := pr (M.face R (rep R z.2).1 z.1 (rep R z.2).2)

lemma hom_cell (r : unitInterval) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    M.hom (R := R) (r, R.cell q p) = pr (M.face R q r p) :=
  M.face_eq (rep_mem R _) hp (cell_rep R _) r.2

end Pair

/-- Two self-maps whose lifts induce the same action on the deck group are homotopic. -/
theorem homotopic_of_push_eq (R : HalfRealization G S) (hX : FillsCubes (Cov S))
    {f g : C(S, S)} {F F' : C(Cov S, Cov S)} (hF : Lifts F f) (hF' : Lifts F' g)
    (h : ∀ γ, push F γ = push F' γ) : f.Homotopic g := by
  let M : Pair S := ⟨F, F', push F, push_spec hF, fun γ u => by rw [h]; exact push_spec hF' γ u, hX⟩
  refine ⟨⟨⟨M.hom (R := R), continuous_param R fun q => ?_⟩, fun s => ?_, fun s => ?_⟩⟩
  · refine ((continuous_pr.comp ((M.exists_face R q).choose_spec.1.comp
      (show Continuous fun z : unitInterval × Plane => ((z.1 : ℝ), clp z.2) by fun_prop)))).congr
      fun z => ?_
    exact (M.hom_cell z.1 q (clp_mem z.2)).symm
  · obtain ⟨q, p, hp, rfl⟩ := R.surj s
    change M.hom (R := R) (0, _) = _
    rw [M.hom_cell 0 q hp]
    change pr ((M.exists_face R q).choose 0 p) = _
    rw [((M.exists_face R q).choose_spec.2.1 p hp).1, hF, (tile0 R q).proj' hp,
      show (tile0 R q).x = (q, false) from mk'_x _ _ _ _]; rfl
  · obtain ⟨q, p, hp, rfl⟩ := R.surj s
    change M.hom (R := R) (1, _) = _
    rw [M.hom_cell 1 q hp]
    change pr ((M.exists_face R q).choose 1 p) = _
    rw [((M.exists_face R q).choose_spec.2.1 p hp).2, hF', (tile0 R q).proj' hp,
      show (tile0 R q).x = (q, false) from mk'_x _ _ _ _]; rfl

end
end Fried.NormalForm
