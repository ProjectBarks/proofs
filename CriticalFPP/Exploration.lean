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

public import CriticalFPP.Basic

/-!
# Layered exploration

The passage time is explored layer by layer. An induction over exploration states bounds the
value `Q` of every state for an abstract criterion `Pot`.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Relation
open Classical

noncomputable section

/-- Steps of a multigraph with weights `w`. -/
def gstep {V E : Type*} (G : Multigraph V E) (w : E → ℕ) (x y : V) (c : ℕ) : Prop :=
  ∃ e, G.Step e x y ∧ w e = c

/-- 0/1 weights of a configuration. -/
def bw {E : Type*} (ω : E → Bool) (e : E) : ℕ := if ω e then 0 else 1

/-- An abstract criterion for the layered exploration. `Good q a b σ` says that the value `q`
is acceptable for a state with probabilities `a ≤ b` and slack `σ`. -/
structure Pot {E : Type*} (r : E → ℝ) where
  z : ℝ
  φ : ℕ → ℝ
  hφ : ∀ k, φ (k + 1) = z * φ k
  η : E → ℝ
  ηnn : ∀ e, 0 ≤ η e
  Good : ℝ → ℝ → ℝ → ℝ → Prop
  one : ∀ σ, 0 ≤ σ → Good (φ 0) 1 1 σ
  exh : ∀ m b b' σ σ', 0 < b → b ≤ b' → b' ≤ 1 → 0 ≤ σ' → σ' ≤ σ → Good m b' b' σ' →
    Good (z * m) 0 b σ
  step : ∀ e q1 q0 a1 a0 b b1 c σ σ1 σ0, 0 ≤ a0 → a0 ≤ b → 0 ≤ a1 → a1 ≤ b1 → 0 < b → b ≤ b1 → b1 ≤ 1 →
      r e * a1 + (1 - r e) * a0 ≤ b → 0 ≤ c → b = r e * b1 + (1 - r e) * c →
      0 ≤ σ1 → σ1 + η e ≤ σ → 0 ≤ σ0 → σ0 + η e ≤ σ →
      Good q1 a1 b1 σ1 → Good q0 a0 b σ0 →
      Good (r e * q1 + (1 - r e) * q0) (r e * a1 + (1 - r e) * a0) b σ

section Core
variable {V E : Type*} [Fintype E] (G : Multigraph V E) (A : Set V)

/-- `e` leaves `K` with exit `v`. -/
def Leaves (K : Set V) (e : E) (v : V) : Prop := ∃ x ∈ K, G.Step e x v ∧ v ∉ K

/-- Edges that may still be used. -/
def live (K : Set V) : Finset E := univ.filter fun e => ∃ x y, G.Step e x y ∧ y ∉ K

/-- Open steps avoiding `F`. -/
def ostep (ω : E → Bool) (F : Set E) (x y : V) : Prop := ∃ e, e ∉ F ∧ ω e = true ∧ G.Step e x y

/-- Vertices reachable from `K` along open edges outside `F`. -/
def rch (ω : E → Bool) (K : Set V) (F : Set E) : Set V :=
  {y | ∃ x ∈ K, ReflTransGen (ostep G ω F) x y}

/-- `C` together with the exits of edges leaving `C`. -/
def plus (C : Set V) : Set V := {y | y ∈ C ∨ ∃ e, ∃ x ∈ C, G.Step e x y}

def hits (C : Set V) : Prop := ∃ y ∈ C, y ∈ A

def T (ω : E → Bool) (K : Set V) : ℕ := dist (gstep G (bw ω)) K A

variable {G A}

lemma mem_live {K : Set V} {e : E} : e ∈ live G K ↔ ∃ x y, G.Step e x y ∧ y ∉ K := by
  simp [live]

lemma live_anti {K K' : Set V} (h : K ⊆ K') : live G K' ⊆ live G K := by
  intro e he
  obtain ⟨x, y, hs, hy⟩ := mem_live.1 he
  exact mem_live.2 ⟨x, y, hs, fun h' => hy (h h')⟩

lemma leaves_live {K : Set V} {e : E} {v : V} (h : Leaves G K e v) : e ∈ live G K := by
  obtain ⟨x, _, hs, hv⟩ := h
  exact mem_live.2 ⟨x, v, hs, hv⟩

lemma leaves_dead {K K' : Set V} {e : E} {v : V} (h : Leaves G K e v) (hK : K ⊆ K')
    (hv : v ∈ K') : e ∉ live G K' := by
  obtain ⟨x, hx, hs, _⟩ := h
  intro hl
  obtain ⟨a, b, hs', hb⟩ := mem_live.1 hl
  have hx' := hK hx
  unfold Multigraph.Step at hs hs'
  rcases hs with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ <;> rcases hs' with ⟨h3, h4⟩ | ⟨_, h3, h4⟩ <;>
    subst h1 h2 h3 h4 <;> contradiction

lemma leaves_mono {K K' : Set V} {e : E} {v : V} (h : Leaves G K e v) (hK : K ⊆ K')
    (hl : e ∈ live G K') : Leaves G K' e v := by
  by_cases hv : v ∈ K'
  · exact absurd hl (leaves_dead h hK hv)
  · obtain ⟨x, hx, hs, _⟩ := h
    exact ⟨x, hK hx, hs, hv⟩

lemma sub_rch (ω : E → Bool) (K : Set V) (F : Set E) : K ⊆ rch G ω K F :=
  fun x hx => ⟨x, hx, ReflTransGen.refl⟩

lemma rch_closed {ω : E → Bool} {K C : Set V} {F : Set E} (hK : K ⊆ C)
    (hC : ∀ x y, x ∈ C → ostep G ω F x y → y ∈ C) : rch G ω K F ⊆ C := by
  rintro y ⟨x, hx, h⟩
  induction h with
  | refl => exact hK hx
  | tail _ hs ih => exact hC _ _ ih hs

lemma rch_step {ω : E → Bool} {K : Set V} {F : Set E} {x y : V} (hx : x ∈ rch G ω K F)
    (hs : ostep G ω F x y) : y ∈ rch G ω K F := by
  obtain ⟨a, ha, h⟩ := hx
  exact ⟨a, ha, h.tail hs⟩

lemma rch_mono {ω : E → Bool} {K K' : Set V} {F F' : Set E} (hK : K ⊆ K') (hF : F' ⊆ F) :
    rch G ω K F ⊆ rch G ω K' F' :=
  rch_closed (hK.trans (sub_rch _ _ _)) fun _ _ hx ⟨e, he, ho, hs⟩ =>
    rch_step hx ⟨e, fun h => he (hF h), ho, hs⟩

lemma rch_open {ω : E → Bool} {K : Set V} {F : Set E} {e : E} {v : V} (hl : Leaves G K e v)
    (he : e ∉ F) (ho : ω e = true) : rch G ω K F = rch G ω (insert v K) F := by
  apply Set.Subset.antisymm (rch_mono (Set.subset_insert _ _) le_rfl)
  obtain ⟨x, hx, hs, _⟩ := hl
  exact rch_closed (Set.insert_subset (rch_step (sub_rch _ _ _ hx) ⟨e, he, ho, hs⟩)
    (sub_rch _ _ _)) fun _ _ => rch_step

lemma rch_shut {ω : E → Bool} {K : Set V} {F : Set E} {e : E} (ho : ω e = false) :
    rch G ω K F = rch G ω K (insert e F) := by
  apply Set.Subset.antisymm _ (rch_mono le_rfl (Set.subset_insert _ _))
  refine rch_closed (sub_rch _ _ _) fun _ _ hx ⟨e', he, ho', hs⟩ => rch_step hx ⟨e', ?_, ho', hs⟩
  rintro (rfl | h)
  · simp [ho] at ho'
  · exact he h

lemma rch_congr {ω ω' : E → Bool} {K : Set V} {F : Set E}
    (h : ∀ e, e ∈ live G K → e ∉ F → ω e = ω' e) : rch G ω K F = rch G ω' K F := by
  have aux : ∀ ω ω' : E → Bool, (∀ e, e ∈ live G K → e ∉ F → ω e = ω' e) →
      rch G ω K F ⊆ rch G ω' K F := by
    intro ω ω' h
    refine rch_closed (sub_rch _ _ _) fun x y hx ⟨e, he, ho, hs⟩ => ?_
    by_cases hy : y ∈ K
    · exact sub_rch _ _ _ hy
    · exact rch_step hx ⟨e, he, (h e (mem_live.2 ⟨x, y, hs, hy⟩) he) ▸ ho, hs⟩
  exact Set.Subset.antisymm (aux _ _ h) (aux _ _ fun e a b => (h e a b).symm)

lemma rch_exh {ω : E → Bool} {K : Set V} {F : Set E}
    (h : ∀ e v, Leaves G K e v → e ∈ F) : rch G ω K F = K := by
  refine Set.Subset.antisymm (rch_closed le_rfl fun x y hx ⟨e, he, _, hs⟩ => ?_) (sub_rch _ _ _)
  by_contra hy
  exact he (h e y ⟨x, hx, hs, hy⟩)

lemma path_of_rch {ω : E → Bool} {x y : V} {F : Set E} (h : ReflTransGen (ostep G ω F) x y) :
    Path (gstep G (bw ω)) x y 0 := by
  induction h with
  | refl => exact Path.nil _
  | tail _ hs ih =>
    obtain ⟨e, _, ho, hs⟩ := hs
    exact ih.tail (w := 0) ⟨e, hs, by simp [bw, ho]⟩

lemma rch_of_path {ω : E → Bool} {x y : V} {c : ℕ} (h : Path (gstep G (bw ω)) x y c) (hc : c = 0) :
    ReflTransGen (ostep G ω ∅) x y := by
  induction h with
  | nil => exact ReflTransGen.refl
  | cons hs _ ih =>
    obtain ⟨e, hs, rfl⟩ := hs
    cases ho : ω e
    · simp [bw, ho] at hc
    · exact ReflTransGen.head ⟨e, by simp, ho, hs⟩ (ih (by simpa [bw, ho] using hc))

/-- Reachability ignoring weights. -/
def Conn (G : Multigraph V E) (A K : Set V) : Prop :=
  ∃ k, Within (gstep G (fun _ => 0)) K A k

lemma within_bw {ω : E → Bool} {K : Set V} (h : Conn G A K) :
    ∃ k, Within (gstep G (bw ω)) K A k := by
  obtain ⟨k, x, hx, y, hy, c, hc, hp⟩ := h
  clear hc
  have : ∃ c', Path (gstep G (bw ω)) x y c' := by
    clear hx hy
    induction hp with
    | nil => exact ⟨0, Path.nil _⟩
    | cons hs _ ih =>
      obtain ⟨e, hs, _⟩ := hs
      obtain ⟨c', hc'⟩ := ih
      exact ⟨_, Path.cons ⟨e, hs, rfl⟩ hc'⟩
  obtain ⟨c', hc'⟩ := this
  exact ⟨c', x, hx, y, hy, c', le_rfl, hc'⟩

lemma Conn.mono {K K' : Set V} (h : Conn G A K) (hK : K ⊆ K') : Conn G A K' := by
  obtain ⟨k, x, hx, rest⟩ := h
  exact ⟨k, x, hK hx, rest⟩

lemma T_zero_iff {ω : E → Bool} {K : Set V} (h : Conn G A K) :
    T G A ω K = 0 ↔ hits A (rch G ω K ∅) := by
  rw [T, ← Nat.le_zero, dist_le_iff (within_bw h)]
  constructor
  · rintro ⟨x, hx, y, hy, c, hc, hp⟩
    exact ⟨y, ⟨x, hx, rch_of_path hp (by omega)⟩, hy⟩
  · rintro ⟨y, ⟨x, hx, hr⟩, hy⟩
    exact ⟨x, hx, y, hy, 0, le_rfl, path_of_rch hr⟩

/-- First exit of a walk from a set. -/
lemma first_exit {st : V → V → ℕ → Prop} {C : Set V} {x y : V} {c : ℕ} (hp : Path st x y c)
    (hx : x ∈ C) (hy : y ∉ C) :
    ∃ a ∈ C, ∃ b, b ∉ C ∧ ∃ w c1 c2, st a b w ∧ Path st x a c1 ∧ Path st b y c2 ∧
      c1 + w + c2 = c := by
  induction hp with
  | nil => exact absurd hx hy
  | @cons x z y w c hs hp ih =>
    by_cases hz : z ∈ C
    · obtain ⟨a, ha, b, hb, w', c1, c2, h1, h2, h3, h4⟩ := ih hz hy
      exact ⟨a, ha, b, hb, w', w + c1, c2, h1, Path.cons hs h2, h3, by omega⟩
    · exact ⟨x, hx, z, hz, w, 0, c, hs, Path.nil _, hp, by omega⟩

lemma exists_leaves {K : Set V} (h : Conn G A K) (hn : ¬ hits A K) : ∃ e v, Leaves G K e v := by
  obtain ⟨k, x, hx, y, hy, c, _, hp⟩ := h
  obtain ⟨a, ha, b, hb, w, _, _, ⟨e, hs, _⟩, _⟩ := first_exit hp hx fun h' => hn ⟨y, h', hy⟩
  exact ⟨e, b, a, ha, hs, hb⟩

lemma sub_plus (C : Set V) : C ⊆ plus G C := fun _ h => Or.inl h

lemma T_succ {ω : E → Bool} {K : Set V} (h : Conn G A K) (hn : ¬ hits A (rch G ω K ∅)) :
    T G A ω K = T G A ω (plus G (rch G ω K ∅)) + 1 := by
  set C := rch G ω K ∅ with hC
  have hKC : K ⊆ plus G C := (sub_rch ω K ∅).trans (sub_plus C)
  apply le_antisymm
  · obtain ⟨x, hx, y, hy, hp⟩ := dist_spec (within_bw (ω := ω) (h.mono hKC))
    rcases hx with hx | ⟨e, a, ⟨a0, ha0, hr⟩, hs⟩
    · obtain ⟨a0, ha0, hr⟩ := hx
      have := dist_le (S := K) ha0 hy ((path_of_rch hr).trans hp)
      unfold T; omega
    · have h1 : bw ω e ≤ 1 := by unfold bw; split_ifs <;> omega
      have := dist_le (S := K) ha0 hy ((path_of_rch hr).trans (Path.cons ⟨e, hs, rfl⟩ hp))
      unfold T; omega
  · obtain ⟨x, hx, y, hy, hp⟩ := dist_spec (within_bw (ω := ω) h)
    obtain ⟨a, ha, b, hb, w, c1, c2, ⟨e, hs, rfl⟩, _, h3, h4⟩ :=
      first_exit (C := C) hp (sub_rch ω K ∅ hx) fun h' => hn ⟨y, h', hy⟩
    have hcl : bw ω e = 1 := by
      cases ho : ω e
      · simp [bw, ho]
      · exact absurd (rch_step ha ⟨e, by simp, ho, hs⟩) hb
    have := dist_le (S := plus G C) (Or.inr ⟨e, a, ha, hs⟩) hy h3
    unfold T; omega

lemma within_transfer {ω ω' : E → Bool} {K : Set V} (h : ∀ e ∈ live G K, ω e = ω' e) {k : ℕ}
    (hw : Within (gstep G (bw ω)) K A k) : Within (gstep G (bw ω')) K A k := by
  obtain ⟨x, hx, y, hy, c, hc, hp⟩ := hw
  suffices H : Within (gstep G (bw ω')) K A c ∨ Path (gstep G (bw ω')) x y c by
    rcases H with ⟨x', hx', y', hy', c', hc', hp'⟩ | hp'
    · exact ⟨x', hx', y', hy', c', hc'.trans hc, hp'⟩
    · exact ⟨x, hx, y, hy, c, hc, hp'⟩
  clear hx hc
  induction hp with
  | nil x => exact Or.inr (Path.nil x)
  | @cons x z y w c hs hp ih =>
    by_cases hz : z ∈ K
    · rcases ih hy with ⟨x', hx', y', hy', c', hc', hp'⟩ | hp'
      · exact Or.inl ⟨x', hx', y', hy', c', by omega, hp'⟩
      · exact Or.inl ⟨z, hz, y, hy, c, by omega, hp'⟩
    · rcases ih hy with ⟨x', hx', y', hy', c', hc', hp'⟩ | hp'
      · exact Or.inl ⟨x', hx', y', hy', c', by omega, hp'⟩
      · obtain ⟨e, hs, rfl⟩ := hs
        exact Or.inr (Path.cons ⟨e, hs, by simp [bw, h e (mem_live.2 ⟨x, z, hs, hz⟩)]⟩ hp')

lemma T_congr {ω ω' : E → Bool} {K : Set V} (h : ∀ e ∈ live G K, ω e = ω' e) :
    T G A ω K = T G A ω' K :=
  dist_eq_of_iff fun _ => ⟨within_transfer h, within_transfer fun e he => (h e he).symm⟩

/-- Pointwise value of a state. -/
def qv (G : Multigraph V E) (A : Set V) {r : E → ℝ} (P : Pot r) (K : Set V) (F : Set E) (ω : E → Bool) : ℝ :=
  if hits A (rch G ω K F) then P.φ 0 else P.z * P.φ (T G A ω (plus G (rch G ω K F)))

def Q (G : Multigraph V E) (A : Set V) (r : E → ℝ) (P : Pot r) (K : Set V) (F : Set E) : ℝ :=
  ex r (qv G A P K F)

def pa (G : Multigraph V E) (A : Set V) (r : E → ℝ) (K : Set V) (F : Set E) : ℝ :=
  ex r fun ω => ind (hits A (rch G ω K F))

lemma Q_empty {r : E → ℝ} {P : Pot r} {K : Set V} (h : Conn G A K) :
    Q G A r P K ∅ = ex r fun ω => P.φ (T G A ω K) := by
  refine ex_congr r fun ω => ?_
  unfold qv
  split_ifs with hh
  · rw [(T_zero_iff h).2 hh]
  · rw [T_succ h hh, P.hφ]


/-- Invariant: forbidden edges that are still live leave `K`. -/
def Inv (G : Multigraph V E) (K : Set V) (F : Finset E) : Prop :=
  ∀ e ∈ F, e ∈ live G K → ∃ v, Leaves G K e v

def slack (G : Multigraph V E) {r : E → ℝ} (P : Pot r) (K : Set V) (F : Finset E) : ℝ :=
  ∑ e ∈ live G K \ F, P.η e

lemma slack_nonneg {r : E → ℝ} (P : Pot r) (K : Set V) (F : Finset E) : 0 ≤ slack G P K F :=
  sum_nonneg fun e _ => P.ηnn e

lemma slack_mono {r : E → ℝ} (P : Pot r) {K K' : Set V} {F F' : Finset E} (h : live G K' \ F' ⊆ live G K \ F) :
    slack G P K' F' ≤ slack G P K F :=
  sum_le_sum_of_subset_of_nonneg h fun e _ _ => P.ηnn e

lemma slack_drop {r : E → ℝ} (P : Pot r) {K K' : Set V} {F F' : Finset E} {e : E} (he : e ∈ live G K \ F)
    (h : live G K' \ F' ⊆ (live G K \ F).erase e) :
    slack G P K' F' + P.η e ≤ slack G P K F := by
  unfold slack
  rw [← sum_erase_add _ _ he]
  gcongr
  exact fun _ _ _ => P.ηnn _

lemma pa_nonneg {r : E → ℝ} (hr : Bias r) (K : Set V) (F : Set E) : 0 ≤ pa G A r K F :=
  const_le_ex hr fun _ => ind_nonneg _
lemma pa_le_one {r : E → ℝ} (hr : Bias r) (K : Set V) (F : Set E) : pa G A r K F ≤ 1 :=
  ex_le_const hr fun _ => ind_le_one _
lemma pa_mono {r : E → ℝ} (hr : Bias r) {K K' : Set V} {F F' : Set E} (hK : K ⊆ K')
    (hF : F' ⊆ F) : pa G A r K F ≤ pa G A r K' F' :=
  ex_mono hr fun _ => ind_mono fun ⟨y, hy, hA⟩ => ⟨y, rch_mono hK hF hy, hA⟩

def meas (G : Multigraph V E) (K : Set V) (F : Finset E) : ℕ :=
  (live G K).card + (live G K \ F).card

lemma core_ind {r : E → ℝ} (hr : ∀ e, 0 < r e ∧ r e ≤ 1) (P : Pot r) :
    ∀ n K (F : Finset E), meas G K F = n → Conn G A K → Inv G K F → 0 < pa G A r K ∅ →
      P.Good (Q G A r P K F) (pa G A r K F) (pa G A r K ∅) (slack G P K F) := by
  have hb : Bias r := fun e => ⟨(hr e).1.le, (hr e).2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K F hn hconn hinv hg
  have hsl := slack_nonneg (G := G) P K F
  by_cases hhit : hits A K
  · have hall : ∀ ω (F' : Set E), hits A (rch G ω K F') := fun ω F' =>
      let ⟨y, hy, hA⟩ := hhit; ⟨y, sub_rch ω K F' hy, hA⟩
    have e1 : Q G A r P K F = P.φ 0 := by unfold Q qv; simp [hall, ex_const]
    have e2 : ∀ F' : Set E, pa G A r K F' = 1 := fun F' => by simp [pa, ind_pos (hall _ F'), ex_const]
    rw [e1, e2, e2]; exact P.one _ hsl
  by_cases hex : ∃ e v, Leaves G K e v ∧ e ∉ F
  · obtain ⟨e, v, hl, heF⟩ := hex
    have heF' : e ∉ (F : Set E) := heF
    have hmem : e ∈ live G K \ F := mem_sdiff.2 ⟨(leaves_live hl), heF⟩
    have hK1 : K ⊆ insert v K := Set.subset_insert _ _
    have hnl : e ∉ live G (insert v K) := leaves_dead hl hK1 (Set.mem_insert _ _)
    have hsub1 : live G (insert v K) \ F ⊆ (live G K \ F).erase e := by
      intro i hi
      rw [mem_sdiff] at hi
      exact mem_erase.2 ⟨fun h => hnl (h ▸ hi.1), mem_sdiff.2 ⟨live_anti hK1 hi.1, hi.2⟩⟩
    have hsub0 : live G K \ insert e F = (live G K \ F).erase e := by
      ext i; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hm1 : meas G (insert v K) F < n := by
      rw [← hn]; unfold meas
      have := card_le_card hsub1
      rw [card_erase_of_mem hmem] at this
      have := card_pos.2 ⟨e, hmem⟩
      have := card_le_card (live_anti (G := G) hK1)
      omega
    have hm0 : meas G K (insert e F) < n := by
      rw [← hn]; unfold meas
      rw [hsub0, card_erase_of_mem hmem]
      have := card_pos.2 ⟨e, hmem⟩
      omega
    have hinv1 : Inv G (insert v K) F := fun i hi hli =>
      let ⟨w, hw⟩ := hinv i hi (live_anti hK1 hli); ⟨w, leaves_mono hw hK1 hli⟩
    have hinv0 : Inv G K (insert e F) := fun i hi hli => by
      rcases mem_insert.1 hi with rfl | hi
      · exact ⟨v, hl⟩
      · exact hinv i hi hli
    have hb1 := pa_mono (G := G) (A := A) hb hK1 (le_rfl : (∅ : Set E) ⊆ ∅)
    have ih1 := ih _ hm1 _ _ rfl (hconn.mono hK1) hinv1 (hg.trans_le hb1)
    have ih0 := ih _ hm0 _ _ rfl hconn hinv0 hg
    rw [coe_insert] at ih0
    -- independence
    have i1 : Indep e fun ω => rch G ω (insert v K) F := fun ω b =>
      rch_congr fun i hi _ => Function.update_of_ne (fun (h : i = e) => hnl (h ▸ hi)) _ _
    have i1' : Indep e fun ω => rch G ω (insert v K) ∅ := fun ω b =>
      rch_congr fun i hi _ => Function.update_of_ne (fun (h : i = e) => hnl (h ▸ hi)) _ _
    have i0 : ∀ F' : Set E, Indep e fun ω => rch G ω K (insert e F') := fun F' ω b =>
      rch_congr fun i _ hi => Function.update_of_ne (fun (h : i = e) => hi (Or.inl h)) _ _
    have hT : ∀ ω b (C : Set V), (insert v K ⊆ C) →
        T G A (Function.update ω e b) C = T G A ω C := fun ω b C hC =>
      T_congr fun i hi => Function.update_of_ne (fun (h : i = e) => hnl (live_anti hC (h ▸ hi))) _ _
    have j1 : Indep e (qv G A P (insert v K) F) := fun ω b => by
      have := i1 ω b; dsimp only at this
      simp only [qv, this, hT ω b _ ((sub_rch ω _ _).trans (sub_plus _))]
    have j0 : Indep e (qv G A P K (insert e F)) := fun ω b => by
      have := i0 F ω b; dsimp only at this
      have hv : insert v K ⊆ plus G (rch G ω K (insert e F)) := by
        obtain ⟨x, hx, hs, _⟩ := hl
        exact Set.insert_subset (Or.inr ⟨e, x, sub_rch _ _ _ hx, hs⟩)
          ((sub_rch _ _ _).trans (sub_plus _))
      simp only [qv, this, hT ω b _ hv]
    have k1 : ∀ F' : Set E, Indep e (fun ω => rch G ω (insert v K) F') →
        Indep e fun ω => ind (hits A (rch G ω (insert v K) F')) := fun F' h ω b => by
      have := h ω b; dsimp only at this ⊢; rw [this]
    have k0 : ∀ F' : Set E, Indep e fun ω => ind (hits A (rch G ω K (insert e F'))) :=
      fun F' ω b => by have := i0 F' ω b; dsimp only at this ⊢; rw [this]
    have hQ : Q G A r P K F = r e * Q G A r P (insert v K) F +
        (1 - r e) * Q G A r P K (insert e F) :=
      ex_split r e _ _ _ j1 j0 (fun ω ho => by simp only [qv, rch_open hl heF' ho])
        (fun ω ho => by simp only [qv, rch_shut (K := K) (F := F) ho])
    have ha : pa G A r K F = r e * pa G A r (insert v K) F +
        (1 - r e) * pa G A r K (insert e F) :=
      ex_split r e _ _ _ (k1 _ i1) (k0 _) (fun ω ho => by simp only [rch_open hl heF' ho])
        (fun ω ho => by simp only [rch_shut (K := K) (F := F) ho])
    have hbb : pa G A r K ∅ = r e * pa G A r (insert v K) ∅ +
        (1 - r e) * pa G A r K (insert e ∅) :=
      ex_split r e _ _ _ (k1 _ i1') (k0 _)
        (fun ω ho => by rw [rch_open (F := ∅) hl (Set.notMem_empty e) ho])
        (fun ω ho => by rw [rch_shut (G := G) (K := K) (F := ∅) ho])
    have hq : 0 ≤ 1 - r e := by linarith [(hr e).2]
    have hre := (hr e).1
    have hab := pa_mono (G := G) (A := A) hb (le_rfl : K ⊆ K) (Set.empty_subset (F : Set E))
    rw [hQ, ha]
    exact P.step e _ _ _ _ _ _ _ _ _ _ (pa_nonneg hb _ _) (pa_mono hb le_rfl (Set.empty_subset _)) (pa_nonneg hb _ _)
      (pa_mono hb le_rfl (Set.empty_subset _)) hg hb1 (pa_le_one hb _ _) (ha ▸ hab)
      (pa_nonneg hb _ _) hbb (slack_nonneg P _ _) (slack_drop P hmem hsub1)
      (slack_nonneg P _ _) (slack_drop P hmem hsub0.le) ih1 ih0
  · simp only [not_exists, not_and, not_not] at hex
    have hr0 : ∀ ω, rch G ω K F = K := fun ω => rch_exh hex
    have ha : pa G A r K F = 0 := by simp [pa, hr0, ind_neg hhit, ex_const]
    have hQ : Q G A r P K F = P.z * Q G A r P (plus G K) ∅ := by
      rw [Q_empty (hconn.mono (sub_plus K)), ← ex_mul_left]
      unfold Q qv; simp [hr0, hhit]
    have hsub : live G (plus G K) \ ∅ ⊆ live G K \ F := by
      intro i hi
      rw [sdiff_empty] at hi
      have hi' := live_anti (sub_plus K) hi
      refine mem_sdiff.2 ⟨hi', fun hiF => ?_⟩
      obtain ⟨v, hl⟩ := hinv i hiF hi'
      obtain ⟨x, hx, hs, hv⟩ := hl
      exact leaves_dead ⟨x, hx, hs, hv⟩ (sub_plus K) (Or.inr ⟨i, x, hx, hs⟩) hi
    obtain ⟨e, v, x, hx, hs, hv⟩ := exists_leaves hconn hhit
    have hm : meas G (plus G K) ∅ < n := by
      rw [← hn]; unfold meas
      have := card_le_card hsub
      have : (live G (plus G K)).card < (live G K).card :=
        card_lt_card ⟨live_anti (sub_plus K), fun h =>
          leaves_dead ⟨x, hx, hs, hv⟩ (sub_plus K) (Or.inr ⟨e, x, hx, hs⟩)
            (h (leaves_live ⟨x, hx, hs, hv⟩))⟩
      omega
    have hb1 := pa_mono (G := G) (A := A) hb (sub_plus (G := G) K) (le_rfl : (∅ : Set E) ⊆ ∅)
    have ih1 := ih _ hm _ _ rfl (hconn.mono (sub_plus K)) (by simp [Inv]) (hg.trans_le hb1)
    rw [coe_empty] at ih1
    rw [ha, hQ]
    exact P.exh _ _ _ _ _ hg hb1 (pa_le_one hb _ _) (slack_nonneg P _ _) (slack_mono P hsub) ih1

lemma core {r : E → ℝ} (hr : ∀ e, 0 < r e ∧ r e ≤ 1) (P : Pot r) {K : Set V} (h : Conn G A K)
    (hg : 0 < pa G A r K ∅) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ ∑ e, P.η e ∧ P.Good (ex r fun ω => P.φ (T G A ω K)) (pa G A r K ∅)
      (pa G A r K ∅) σ := by
  refine ⟨slack G P K ∅, slack_nonneg P _ _,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => P.ηnn e, ?_⟩
  have := core_ind hr P _ K ∅ rfl h (by simp [Inv]) hg
  rwa [coe_empty, Q_empty h] at this

end Core
end
end CriticalFPP.Proof

