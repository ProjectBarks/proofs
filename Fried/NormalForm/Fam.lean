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

public import Fried.NormalForm.Disp
public import Fried.NormalForm.Walls

/-! The family of all translates of one cut of the universal cover, indexed by the left cosets
of the cyclic group preserving the cut, as a system of nested walls. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth (exists_int_add)
open Fried.Invariance (Cov Deck pr finite_smul_inter)

noncomputable section
open Classical

variable {S : Surface}

/-- The union of the translates of `C` by powers of `γ`. -/
def zone (γ : Deck S) (C : Set (Cov S)) : Set (Cov S) :=
  {u | ∃ n : ℤ, ∃ w ∈ C, γ ^ n • w = u}

lemma mem_zone {γ : Deck S} {C : Set (Cov S)} {u : Cov S} (h : u ∈ C) (n : ℤ) :
    γ ^ n • u ∈ zone γ C := ⟨n, u, h, rfl⟩

lemma self_mem_zone {γ : Deck S} {C : Set (Cov S)} {u : Cov S} (h : u ∈ C) : u ∈ zone γ C :=
  ⟨0, u, h, by simp⟩

lemma smul_mem_zone {γ : Deck S} {C : Set (Cov S)} {u : Cov S} (n : ℤ) :
    γ ^ n • u ∈ zone γ C ↔ u ∈ zone γ C := by
  constructor
  · rintro ⟨m, w, hw, e⟩
    exact ⟨-n + m, w, hw, by rw [zpow_add, mul_smul, e, zpow_neg, inv_smul_smul]⟩
  · rintro ⟨m, w, hw, rfl⟩
    exact ⟨n + m, w, hw, by rw [zpow_add, mul_smul]⟩

lemma zone_mono {γ : Deck S} {C C' : Set (Cov S)} (h : C ⊆ C') : zone γ C ⊆ zone γ C' :=
  fun _ ⟨n, w, hw, e⟩ => ⟨n, w, h hw, e⟩

lemma isClosed_zone (γ : Deck S) {C : Set (Cov S)} (hC : IsCompact C) : IsClosed (zone γ C) := by
  convert isClosed_translates hC (range fun n : ℤ => γ ^ n) using 1
  ext u
  simp only [zone, mem_ofPred_eq, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨n, w, hw, rfl⟩; exact ⟨_, ⟨n, rfl⟩, w, hw, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, w, hw, rfl⟩; exact ⟨n, w, hw, rfl⟩

/-! ### Cosets -/

/-- The walls: left cosets of `⟨γ⟩`. -/
abbrev Wl (γ : Deck S) := Deck S ⧸ Subgroup.zpowers γ

lemma wl_eq {γ a b : Deck S} : (a : Wl γ) = b ↔ ∃ n : ℤ, b = a * γ ^ n := by
  rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn, mul_inv_cancel_left]⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by group⟩

lemma wl_ind {γ : Deck S} {P : Wl γ → Prop} (h : ∀ δ : Deck S, P δ) (i : Wl γ) : P i :=
  QuotientGroup.induction_on i h

lemma wl_smul (γ δ a : Deck S) : δ • (a : Wl γ) = ((δ * a : Deck S) : Wl γ) := rfl

/-- Only finitely many walls have their zone meeting a compact set. -/
lemma finite_zone_inter (γ : Deck S) {C K : Set (Cov S)} (hC : IsCompact C) (hK : IsCompact K) :
    {i : Wl γ | ∃ δ : Deck S, (δ : Wl γ) = i ∧ ∃ u ∈ zone γ C, δ • u ∈ K}.Finite := by
  refine ((finite_smul_inter hC hK).image (QuotientGroup.mk : Deck S → Wl γ)).subset ?_
  rintro _ ⟨δ, rfl, _, ⟨n, w, hw, rfl⟩, hk⟩
  exact ⟨δ * γ ^ n, ⟨w, hw, by rwa [mul_smul]⟩, wl_eq.2 ⟨-n, by group⟩⟩

/-! ### Cuts -/

/-- `η` rises from `0` to `1` across the middle band of `L` and is constant elsewhere. -/
structure LStrip.IsEta {N : Annulus S} (L : LStrip N) (η : Cov S → ℝ) : Prop where
  cont : Continuous η
  on : ∀ θ t, η (L.f θ t) = ramp t
  off : ∀ u, (η u = 0 ∨ η u = 1) ∨ ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), L.f θ t = u

lemma LStrip.exists_isEta {N : Annulus S} (L : LStrip N) : ∃ η, L.IsEta η :=
  let ⟨η, a, b, c⟩ := L.exists_eta; ⟨η, a, b, c⟩

lemma half_eq_ramp {t : ℝ} (h : ramp t = 1 / 2) : t = 1 / 2 := by
  have := mem_of_ramp (t := t) (by rw [h]; norm_num)
  rw [ramp_mid (Ioo_subset_Icc_self this)] at h; linarith

lemma ramp_half : ramp (1 / 2) = 1 / 2 := by rw [ramp_mid (by norm_num)]; norm_num

/-- A side function is constant along a preconnected set avoiding the middle. -/
lemma side_const {h : Cov S → ℝ} (hc : Continuous h) {U : Set (Cov S)} (hU : IsPreconnected U)
    (hne : ∀ u ∈ U, h u ≠ 1 / 2) {u v : Cov S} (hu : u ∈ U) (hv : v ∈ U) :
    (1 / 2 < h u ↔ 1 / 2 < h v) := by
  have key : ∀ {u v}, u ∈ U → v ∈ U → 1 / 2 < h u → 1 / 2 < h v := fun {u v} hu hv h1 => by
    by_contra h2
    obtain ⟨w, hw, e⟩ := hU.intermediate_value hv hu hc.continuousOn ⟨not_lt.1 h2, h1.le⟩
    exact hne w hw e
  exact ⟨key hu hv, key hv hu⟩

namespace LStrip.IsEta
variable {N : Annulus S} {L : LStrip N} {η : Cov S → ℝ} (H : L.IsEta η)
include H

lemma half_iff {u : Cov S} : η u = 1 / 2 ↔ ∃ θ, L.f θ (1 / 2) = u := by
  constructor
  · intro e
    rcases H.off u with (h | h) | ⟨θ, t, -, rfl⟩
    · rw [h] at e; norm_num at e
    · rw [h] at e; norm_num at e
    · rw [H.on] at e; exact ⟨θ, by rw [half_eq_ramp e]⟩
  · rintro ⟨θ, rfl⟩; rw [H.on, ramp_half]

lemma mem_Icc (u : Cov S) : η u ∈ Icc (0 : ℝ) 1 := by
  rcases H.off u with (h | h) | ⟨θ, t, -, rfl⟩
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [H.on]; exact ramp_mem t

/-- Uniqueness of the side function. -/
lemma unique {η' : Cov S → ℝ} (H' : L.IsEta η') : η = η' := by
  have key : ∀ {η η' : Cov S → ℝ}, L.IsEta η → L.IsEta η' → ∀ u, η u = 1 → η' u = 1 := by
    intro η η' H H' u hu
    by_contra hne
    -- compare along a path to the upper side
    let q := PathConnectedSpace.somePath u (L.f 0 1)
    have hq : Continuous q.extend := q.continuous_extend
    have hint : ∀ {η : Cov S → ℝ}, L.IsEta η → ∀ w, (η w : UnitAddCircle) = L.phi w := by
      intro η H w
      rcases H.off w with (h | h) | ⟨θ, t, -, rfl⟩
      · rw [h, LStrip.phi]; split_ifs with hb
        · obtain ⟨θ, t, -, rfl⟩ := hb; rw [H.on] at h; rw [L.proj, psi_P, h]
        · rfl
      · rw [h, LStrip.phi]; split_ifs with hb
        · obtain ⟨θ, t, -, rfl⟩ := hb; rw [H.on] at h; rw [L.proj, psi_P, h]
        · exact Growth.coe_one'
      · rw [H.on, L.phi_f]
    have := Growth.int_const (f := fun r => η (q.extend r) - η' (q.extend r)) isPreconnected_univ
      ((H.cont.comp hq).sub (H'.cont.comp hq)).continuousOn
      (fun r _ => by rw [AddCircle.coe_sub, hint H, hint H', sub_self]) (mem_univ 0) (mem_univ 1)
    simp only [Path.extend_zero, Path.extend_one, H.on, H'.on, sub_self] at this
    exact hne (by linarith)
  funext u
  by_cases hm : ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), L.f θ t = u
  · obtain ⟨θ, t, -, rfl⟩ := hm; rw [H.on, H'.on]
  rcases (H.off u).resolve_right hm with h | h
  · rcases (H'.off u).resolve_right hm with h' | h'
    · rw [h, h']
    · rw [key H' H u h'] at h; norm_num at h
  · rw [h, key H H' u h]

lemma smul_eq (u : Cov S) : η (L.γ • u) = η u := by
  have H' : L.IsEta fun u => η (L.γ • u) := by
    refine ⟨by have := H.cont; fun_prop, fun θ t => by rw [← L.per, H.on], fun u => ?_⟩
    rcases H.off (L.γ • u) with h | ⟨θ, t, ht, e⟩
    · exact .inl h
    · refine .inr ⟨θ - 1, t, ht, ?_⟩
      apply MulAction.injective L.γ
      simp only; rw [← L.per, sub_add_cancel, e]
  exact congrFun (H'.unique H) u

end LStrip.IsEta

lemma inv_zpow {X : Type} {h : Cov S → X} {γ : Deck S} (hi : ∀ u, h (γ • u) = h u) (n : ℤ)
    (u : Cov S) : h (γ ^ n • u) = h u := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm, zpow_one_add, mul_smul, hi, ih]
  | pred n ih => rw [← hi, ← mul_smul, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -n by ring, ih]

/-- The side of the cut `h` on which `u` lies. -/
def sd (r : ℝ) : Bool := decide (1 / 2 < r)

lemma sd_eq {a b : ℝ} (h : 1 / 2 < a ↔ 1 / 2 < b) : sd a = sd b := decide_eq_decide.2 h

lemma sd_const {h : Cov S → ℝ} (hc : Continuous h) {U : Set (Cov S)} (hU : IsPreconnected U)
    (hne : ∀ u ∈ U, h u ≠ 1 / 2) {u v : Cov S} (hu : u ∈ U) (hv : v ∈ U) : sd (h u) = sd (h v) :=
  sd_eq (side_const hc hU hne hu hv)

lemma sd_half : sd (1 / 2) = false := by simp [sd]

/-- A path in the cover. -/
def pth' (u v : Cov S) : ℝ → Cov S := (PathConnectedSpace.somePath u v).extend

lemma continuous_pth' (u v : Cov S) : Continuous (pth' u v) := Path.continuous_extend _
lemma pth'_zero (u v : Cov S) : pth' u v 0 = u := Path.extend_zero _
lemma pth'_one (u v : Cov S) : pth' u v 1 = v := Path.extend_one _

/-- A cut of the cover, invariant under `γ`, whose translates by other cosets are disjoint. -/
structure Fam (γ : Deck S) where
  h : Cov S → ℝ
  cont : Continuous h
  inv : ∀ u, h (γ • u) = h u
  C : Set (Cov S)
  cpt : IsCompact C
  sub : ∀ u, h u = 1 / 2 → u ∈ zone γ C
  conn : IsConnected {u | h u = 1 / 2}
  disj : ∀ δ : Deck S, δ ∉ Subgroup.zpowers γ → ∀ u, h u = 1 / 2 → h (δ • u) ≠ 1 / 2

namespace Fam
variable {γ : Deck S} (A : Fam γ)

/-- The cut of wall `i`. -/
def H (i : Wl γ) (u : Cov S) : ℝ := A.h ((Quotient.out i)⁻¹ • u)

lemma H_mk (δ : Deck S) (u : Cov S) : A.H (δ : Wl γ) u = A.h (δ⁻¹ • u) := by
  obtain ⟨n, hn⟩ := wl_eq.1 (QuotientGroup.out_eq' (s := Subgroup.zpowers γ) (δ : Wl γ)).symm
  rw [H, hn, mul_inv_rev, mul_smul, ← zpow_neg, inv_zpow A.inv]

lemma H_smul (δ : Deck S) (i : Wl γ) (u : Cov S) : A.H (δ • i) (δ • u) = A.H i u := by
  induction i using wl_ind with | _ a => ?_
  rw [wl_smul, H_mk, H_mk, ← mul_smul, mul_inv_rev, inv_mul_cancel_right]

lemma cont_H (i : Wl γ) : Continuous (A.H i) := A.cont.comp (continuous_const_smul _)

lemma line_eq (i : Wl γ) : {u | A.H i u = 1 / 2} = (Quotient.out i • ·) '' {u | A.h u = 1 / 2} := by
  ext u
  exact ⟨fun h => ⟨_, h, smul_inv_smul _ _⟩, by rintro ⟨w, hw, rfl⟩; simpa [H] using hw⟩

lemma conn_H (i : Wl γ) : IsConnected {u | A.H i u = 1 / 2} :=
  A.line_eq i ▸ A.conn.image _ (continuous_const_smul _).continuousOn

/-- A point of wall `i`. -/
def pt (i : Wl γ) : Cov S := (A.conn_H i).nonempty.some

lemma pt_mem (i : Wl γ) : A.H i (A.pt i) = 1 / 2 := (A.conn_H i).nonempty.some_mem

lemma ne_of {i j : Wl γ} (hij : i ≠ j) {u : Cov S} (hu : A.H i u = 1 / 2) : A.H j u ≠ 1 / 2 := by
  induction i using wl_ind with | _ a => ?_
  induction j using wl_ind with | _ b => ?_
  rw [H_mk] at hu ⊢
  have := A.disj (b⁻¹ * a) (fun hm => hij (QuotientGroup.eq.2 hm).symm) _ hu
  rwa [← mul_smul, mul_inv_cancel_right] at this

/-- The configuration of a point. -/
def σ (u : Cov S) (i : Wl γ) : Bool := sd (A.H i u)

/-- The side of wall `i` containing wall `j`. -/
def n (i j : Wl γ) : Bool := A.σ (A.pt j) i

lemma σ_line {i j : Wl γ} (hij : i ≠ j) {u : Cov S} (hu : A.H j u = 1 / 2) : A.σ u i = A.n i j :=
  sd_const (A.cont_H i) (A.conn_H j).isPreconnected (fun _ hw => A.ne_of hij.symm hw) hu (A.pt_mem j)

lemma σ_smul (δ : Deck S) (u : Cov S) (i : Wl γ) : A.σ (δ • u) (δ • i) = A.σ u i := by
  rw [σ, σ, H_smul]

lemma ok_aux {i j : Wl γ} (hij : i ≠ j) (u : Cov S) (h : A.σ u i ≠ A.n i j) :
    A.σ u j = A.n j i := by
  let q := pth' u (A.pt i)
  have hq : Continuous q := continuous_pth' _ _
  let T : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | A.H i (q r) = 1 / 2}
  have hT : IsCompact T := isCompact_Icc.inter_right
    (isClosed_eq ((A.cont_H i).comp hq) continuous_const)
  have h1 : (1 : ℝ) ∈ T := ⟨by norm_num, by simp only [q, pth'_one]; exact A.pt_mem i⟩
  obtain ⟨hr, hr'⟩ : sInf T ∈ T := hT.sInf_mem ⟨1, h1⟩
  have q0 : q 0 = u := pth'_zero _ _
  by_cases hs : ∃ s ∈ Icc 0 (sInf T), A.H j (q s) = 1 / 2
  · obtain ⟨s, hs, hs'⟩ := hs
    exfalso; apply h
    rw [← A.σ_line hij hs', ← q0]
    refine sd_const (A.cont_H i) (isPreconnected_Icc.image q hq.continuousOn) ?_
      ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩ ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
    rintro _ ⟨r, hr2, rfl⟩ e
    have : sInf T ≤ r := csInf_le hT.bddBelow ⟨⟨hr2.1, hr2.2.trans (hs.2.trans hr.2)⟩, e⟩
    obtain rfl : r = s := le_antisymm hr2.2 (hs.2.trans this)
    exact A.ne_of hij e hs'
  · push Not at hs
    rw [← A.σ_line hij.symm hr', ← q0]
    refine sd_const (A.cont_H j) (isPreconnected_Icc.image q hq.continuousOn) ?_
      ⟨0, ⟨le_rfl, hr.1⟩, rfl⟩ ⟨_, ⟨hr.1, le_rfl⟩, rfl⟩
    rintro _ ⟨r, hr2, rfl⟩; exact hs r hr2

/-- The jump of wall `i`. -/
def gj (k : ℤ) (i : Wl γ) : Deck S := Quotient.out i * γ ^ k * (Quotient.out i)⁻¹

lemma gj_mk (k : ℤ) (δ : Deck S) : gj (γ := γ) k (δ : Wl γ) = δ * γ ^ k * δ⁻¹ := by
  obtain ⟨n, hn⟩ := wl_eq.1 (QuotientGroup.out_eq' (s := Subgroup.zpowers γ) (δ : Wl γ)).symm
  rw [gj, hn]
  have : γ ^ n * γ ^ k * (γ ^ n)⁻¹ = γ ^ k := by rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
  rw [← this]; group

/-- The wall system with jumps `γ ^ k`. -/
def sys (k : ℤ) : WallSys (Wl γ) (Deck S) where
  g := gj k
  n := A.n
  sep i j l hij hil hjl h := by
    have := A.ok_aux hil.symm (A.pt j) (by rw [A.σ_line hjl.symm (A.pt_mem j)]; exact h.symm)
    rw [A.σ_line hij (A.pt_mem j)] at this; exact this

lemma finite_meet {K : Set (Cov S)} (hK : IsCompact K) :
    {i : Wl γ | ∃ u ∈ K, A.H i u = 1 / 2}.Finite :=
  (finite_zone_inter γ A.cpt hK).subset fun i ⟨u, hu, e⟩ =>
    ⟨Quotient.out i, QuotientGroup.out_eq' i, _, A.sub _ e, by rwa [smul_inv_smul]⟩

lemma finite_dif (u v : Cov S) : (WallSys.dif (A.σ u) (A.σ v)).Finite := by
  have hq := continuous_pth' u v
  refine (A.finite_meet (isCompact_Icc.image hq (s := Icc (0 : ℝ) 1))).subset fun i hi => ?_
  by_contra hc
  apply hi
  have e0 := pth'_zero u v; have e1 := pth'_one u v
  refine sd_const (A.cont_H i) (isPreconnected_Icc.image _ hq.continuousOn) ?_
    ⟨0, left_mem_Icc.2 zero_le_one, e0⟩ ⟨1, right_mem_Icc.2 zero_le_one, e1⟩
  rintro _ ⟨r, hr, rfl⟩ e; exact hc ⟨_, ⟨r, hr, rfl⟩, e⟩

lemma reach (k : ℤ) (o u : Cov S) : (A.sys k).Reach (A.σ o) (A.σ u) :=
  ⟨fun _ _ hij => A.ok_aux hij u, A.finite_dif o u⟩

/-- Near `u`, only the wall through `u` can change side. -/
lemma near (u : Cov S) : ∀ᶠ v in 𝓝 u, ∀ i, A.H i u ≠ 1 / 2 → A.σ v i = A.σ u i := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds u
  let F := {i : Wl γ | (∃ w ∈ K, A.H i w = 1 / 2) ∧ A.H i u ≠ 1 / 2}
  have hF : F.Finite := (A.finite_meet hK).subset fun _ h => h.1
  have hcl : IsClosed (⋃ i ∈ F, {w | A.H i w = 1 / 2}) :=
    hF.isClosed_biUnion fun i _ => isClosed_eq (A.cont_H i) continuous_const
  have hn : u ∉ ⋃ i ∈ F, {w | A.H i w = 1 / 2} := fun h => by
    obtain ⟨i, hi, e⟩ := mem_iUnion₂.1 h; exact hi.2 e
  obtain ⟨V, ⟨hVo, huV, hVc⟩, hV⟩ := (LocallyConnectedSpace.open_connected_basis u).mem_iff.1
    (inter_mem hKn (hcl.isOpen_compl.mem_nhds hn))
  filter_upwards [hVo.mem_nhds huV] with v hv i hi
  exact sd_const (A.cont_H i) hVc.isPreconnected
    (fun w hw e => (hV hw).2 (mem_iUnion₂.2 ⟨i, ⟨⟨w, (hV hw).1, e⟩, hi⟩, e⟩)) hv huV

/-- `D` is constant off the walls and jumps by `g i` when crossing wall `i` upwards. -/
structure Jumps (k : ℤ) (D : Cov S → Deck S) : Prop where
  near : ∀ u, (∀ i, A.H i u ≠ 1 / 2) → ∀ᶠ v in 𝓝 u, D v = D u
  on : ∀ i u, A.H i u = 1 / 2 → ∀ᶠ v in 𝓝 u, D v = D u * (if A.σ v i then gj k i else 1)

lemma eq_acc {k : ℤ} {D : Cov S → Deck S} (hD : A.Jumps k D) (o u : Cov S) :
    D u = D o * (A.sys k).acc (A.σ o) (A.σ u) := by
  have ho : (A.sys k).Ok (A.σ o) := (A.reach k o o).1
  let E := fun v => D v * ((A.sys k).acc (A.σ o) (A.σ v))⁻¹
  have hE : IsLocallyConstant E := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    by_cases hv : ∃ i, A.H i v = 1 / 2
    · obtain ⟨i, hi⟩ := hv
      filter_upwards [A.near v, hD.on i v hi] with w hw hw'
      have hvi : A.σ v i = false := by rw [σ, hi, sd_half]
      have hoth : ∀ j, j ≠ i → A.σ w j = A.σ v j := fun j hj => hw j (A.ne_of hj.symm hi)
      cases hb : A.σ w i
      · have : A.σ w = A.σ v := funext fun j => by
          by_cases hj : j = i
          · rw [hj, hb, hvi]
          · exact hoth j hj
        simp only [E, hw', this, hb]; simp
      · have : A.σ w = WallSys.flip (A.σ v) i := WallSys.eq_flip (by rw [hb, hvi]; rfl) hoth
        have := WallSys.acc_flip ho (A.reach k o v) (this ▸ A.reach k o w)
        simp only [E, hw', hb, ite_true]
        rw [WallSys.eq_flip (τ := A.σ v) (τ' := A.σ w) (i := i) (by rw [hb, hvi]; rfl) hoth, this,
          hvi]
        simp [WallSys.jmp, sys, mul_assoc]
    · push Not at hv
      filter_upwards [A.near v, hD.near v hv] with w hw hw'
      simp only [E, hw', funext fun i => hw i (hv i)]
  have h0 : (A.sys k).acc (A.σ o) (A.σ o) = 1 := by simp [WallSys.acc, WallSys.dif, WallSys.accN]
  have := hE.apply_eq_of_preconnectedSpace u o
  simp only [E, h0, inv_one, mul_one] at this
  rw [← this, inv_mul_cancel_right]

/-- The action on the deck group determined by a jumping displacement. -/
lemma push_of {k : ℤ} {D : Cov S → Deck S} (hD : A.Jumps k D) (o : Cov S) (δ : Deck S) :
    D (δ • o) * δ * (D o)⁻¹ = D o * ((A.sys k).acc (A.σ o) (A.σ (δ • o)) * δ) * (D o)⁻¹ := by
  rw [A.eq_acc hD o (δ • o), mul_assoc (D o)]

end Fam

end
end Fried.NormalForm
