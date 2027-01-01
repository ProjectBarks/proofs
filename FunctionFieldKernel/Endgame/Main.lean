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

public import FunctionFieldKernel.Endgame.Sys

/-!
# Sections 9 and 10 over an abstract adelic group
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Layers

open Real Filter
open scoped Topology

noncomputable section

/-- **Conclusion of Section 10** for the criterion of Proposition 17. -/
theorem not_hasFamily {Γ W L : Type} [Group Γ] [MulAction Γ W] {M : Crit.Model Γ W}
    {logSize : L → ℝ} {good : L → Set Γ} (hcrit : AbelianLayer.NoCover M logSize good)
    {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a) :
    ¬ LayerWindow.HasFamily Φ (fun l => exp (logSize l)) good := by
  rintro ⟨lev, r, s, A, hr, hs, hw⟩
  obtain ⟨d, B, hB, hdom⟩ := LayerWindow.exists_domination hr hs A
  have hC := Crit.Words.one_le_sizeConst Φ
  obtain ⟨ε, hε, hev⟩ := hcrit (1 / 12) _ _ (by norm_num) (zero_le_one.trans hC)
    (Crit.Words.decayConst_pos Φ)
  obtain ⟨X, hno, hlog, hX⟩ := (hev.and ((AbelianLayer.eventually_log_le (log B + d * log r) d hε).and
    (eventually_ge_atTop (12 : ℝ)))).exists
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨j, h1, h2⟩ := LayerWindow.exists_pow_near hr hX1
  obtain ⟨hlev, Y, _, _, Wd, hY, hP, hcov⟩ := hw j
  have hbound : A * s ^ j ≤ exp (ε * X) := by
    have hr0 : 0 < r := by linarith
    have hB0 : 0 < B := by linarith
    calc A * s ^ j ≤ B * (r ^ j) ^ d := hdom j
      _ ≤ B * (r * X) ^ d := by gcongr
      _ = exp (log B + d * log r + d * log X) := by
        rw [exp_add, exp_add, exp_log hB0, exp_nat_mul, exp_nat_mul, exp_log hr0, exp_log hX0,
          mul_pow, mul_assoc]
      _ ≤ exp (ε * X) := exp_le_exp.2 hlog
  have hk : 1 ≤ Crit.width ((AbelianLayer.kk (1 / 12) X : ℝ) ^ 2) := by
    rw [AbelianLayer.width_sq]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hY6 : 6 * Crit.width ((AbelianLayer.kk (1 / 12) X : ℝ) ^ 2) ≤ Fintype.card Y := by
    rw [AbelianLayer.width_sq]
    have : (AbelianLayer.kk (1 / 12) X : ℝ) < 1 / 12 * X + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 6 * (AbelianLayer.kk (1 / 12) X : ℝ) ≤ Fintype.card Y := by linarith
    exact_mod_cast this
  obtain ⟨m, t, hm, ht, hc⟩ := Wd.exists_family hΦ hk hY6
  refine hno (lev j) Wd.perm.ker m t (exp_le_exp.1 (hlev.trans hbound)) inferInstance ⟨?_⟩
    ?_ ((Nat.cast_le.2 hm).trans (hP.trans hbound)) ht (hcov.trans hc)
  · rw [Wd.index_ker]; exact Nat.card_pos.ne'
  · rw [Wd.index_ker]; exact hP.trans hbound

namespace Sys

variable {S : Sys}

/-! ### Section 9 -/

/-- The site at an admissible place. -/
def site {v : S.V} (m : Model (S.Gv v) (S.K v)) : AbelianLayer.Site S.X S.Kc where
  H := LocalGroup.G m.F
  L := LocalGroup.loc m.F m.odd
  ι := ι m
  R := R v
  amb := amb m
  smooth O hO := let ⟨l, hl⟩ := exists_Km_le_map hO; ⟨S.ex l v, fun _ hg => hl (ι_mem_Km m le_rfl hg)⟩
  c := 2
  M := 4 * LocalGroup.q m.F
  shal x := x ∈ S.Kc ∧ LocalGroup.Shal (m.e (S.P.comp v x))
  gen x hx := by
    rw [eq_ι_mul m x]
    exact LocalGroup.Shal.generates m.odd (amb m) hx.2 (rest_mem hx.1)

/-- Common linear bounds for the logarithms of the size and the index of a family. -/
theorem exists_linear {lev : ℕ → S.Lev} {a d : ℝ} (h : ∀ n : ℕ, S.logSize (lev n) ≤ a + d * n) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ n : ℕ, S.logSize (lev n) ≤ A + B * n) ∧
      ∀ n : ℕ, ((S.Km (lev n)).relIndex S.Kc : ℝ) ≤ exp (A + B * n) := by
  have hc := S.c₀_nonneg
  have ha : 0 ≤ max a 0 := le_max_right _ _
  have hd : 0 ≤ max d 0 := le_max_right _ _
  have h1 : ∀ n : ℕ, S.logSize (lev n) ≤ max a 0 + max d 0 * n := fun n =>
    (h n).trans (by gcongr <;> exact le_max_left _ _)
  have h2 : ∀ (n : ℕ) (t : ℝ), t ≤ 1 + S.c₀ → t * (max a 0 + max d 0 * n) ≤
      (1 + S.c₀) * max a 0 + (1 + S.c₀) * max d 0 * n := fun n t ht => by
    rw [mul_assoc, ← mul_add]; exact mul_le_mul_of_nonneg_right ht (by positivity)
  exact ⟨_, _, by positivity, by positivity,
    fun n => (h1 n).trans ((one_mul _).symm.le.trans (h2 n 1 (by linarith))),
    fun n => (S.idx _).2.trans (exp_le_exp.2
      ((mul_le_mul_of_nonneg_left (h1 n) hc).trans (h2 n _ (by linarith))))⟩

/-- A family of levels above `l` of depth at least `c + 2 n` on `Q`. -/
theorem exists_levels {Q : Finset S.V} (hQ : S.admSet Q) (l : S.Lev) (m : Q → ℕ) :
    Nonempty (AbelianLayer.Levels S.X S.Kc S.j (fun i : Q => site (S.md i ((S.admSet_spec Q hQ).2 i i.2)))
      (S.Km l) m S.logSize (S.good Q)) := by
  obtain ⟨a, d, h⟩ := S.raise l Q
  set c := Finset.univ.sup m
  choose lev hle hn hsz using fun n : ℕ => h (c + 2 * n)
  obtain ⟨A, B, -, -, hA, hB⟩ := exists_linear (a := a + d * c) (d := 2 * d) (lev := lev)
    fun n => by have := hsz n; push_cast at this; linarith
  refine ⟨⟨fun n => S.Km (lev n), lev, fun n => level _, fun n i b hb => ?_, A, B, hA, hB,
    fun n t ht => ?_⟩⟩
  · have hsub : S.Km (lev n) ≤ S.Km l := fun x hx =>
      mem_Km.2 fun v => S.K_anti v (hle n v) (mem_Km.1 hx v)
    have hci : m i + 2 * n ≤ S.ex (lev n) i :=
      le_trans (Nat.add_le_add_right (Finset.le_sup (f := m) (Finset.mem_univ i)) _) (hn n i i.2)
    let md := S.md i ((S.admSet_spec Q hQ).2 i i.2)
    have hr : (S.P.incl i (S.P.comp i b))⁻¹ * b ∈ S.Km l ⊓ R (i : S.V) :=
      ⟨mem_Km.2 (forall_rest (v := i) (fun w g => g ∈ S.K w (S.ex l w)) (one_mem _)
        (mem_Km.1 (hsub hb))), rest_mem ((level l).le (hsub hb))⟩
    exact ⟨md.e (S.P.comp i b), LocalGroup.cong_anti hci ((md.mem_K _ _).2 (mem_Km.1 hb i)), _, hr,
      eq_ι_mul md b⟩
  · obtain ⟨ht, s, hs, v, hv, hsh⟩ := S.good_spec Q hQ _ t ht
    exact ⟨mem_Km.2 ht, s, hs, ⟨v, hv⟩, mem_Kc.2 (S.j_mem s), hsh⟩

variable (S) in
/-- **Proposition 19.** -/
theorem perfect : (commutator S.X.C).topologicalClosure = ⊤ := by
  refine AbelianLayer.perfect_of_sites (V := S.W) (L := S.Lev) dense' fun l _ hl => ?_
  obtain ⟨h1, h2, h3⟩ := AbelianLayer.isLayer (X := S.X) (l := l)
  obtain ⟨Q, hQ, hmov⟩ := S.moving _ h1 h2 h3 (fun h => hl (S.noCentral _ h1 h2 h3 h))
    {v | ∃ w : AbelianLayer.W S.X l, w ∉ AbelianLayer.inv (AbelianLayer.repA S.X l) (S.P.incl v)}
    (fun v _ hv g => AbelianLayer.exists_lift_centralizing fun w =>
      (not_not.1 fun h => hv ⟨w, h⟩ : w ∈ AbelianLayer.inv (AbelianLayer.repA S.X l) (S.P.incl v)) g) ∅
  refine ⟨Q, inferInstance, fun i => site (S.md i ((S.admSet_spec Q hQ).2 i i.2)), S.M,
    S.logSize, S.good Q, S.crit Q hQ, fun O hO => ?_, fun B m hB hm => ?_, fun i => ?_⟩
  · obtain ⟨l', hl'⟩ := exists_Km_le_map hO
    exact ⟨_, level l', hl', fun i =>
      ⟨S.ex l' i + 1, Nat.le_add_left _ _, fun _ hg => ι_mem_Km _ (Nat.le_succ _) hg⟩⟩
  · obtain ⟨l', hl'⟩ := exists_Km_le_map hB.isOpen
    rw [Subgroup.map_comap_eq_self_of_surjective S.X.surjective_θ] at hl'
    obtain ⟨Z⟩ := exists_levels hQ l' m
    refine ⟨{ Z with deep := fun n i b hb => ?_ }⟩
    obtain ⟨h, hh, u, hu, e⟩ := Z.deep n i b hb
    exact ⟨h, hh, u, ⟨hl' hu.1, hu.2⟩, e⟩
  · obtain ⟨w, hw⟩ := (hmov i i.2).1
    refine ⟨w, fun h => hw fun g => ?_⟩
    have := h ((S.md i ((S.admSet_spec Q hQ).2 i i.2)).e g)
    change AbelianLayer.repA S.X l (S.P.incl i ((S.md i _).e.symm ((S.md i _).e g))) w = w at this
    rwa [MulEquiv.symm_apply_apply] at this

/-! ### Section 10 -/

variable (S) in
/-- The factors in the form used by `NonabelianLayer`. -/
abbrev factors : NonabelianLayer.AdelicFactors S.X.A S.V S.Gv :=
  ⟨S.P.comp, S.P.incl, S.P.comp_incl, S.P.comp_incl_ne, S.P.ext⟩

theorem K_eq {v : S.V} (m : Model (S.Gv v) (S.K v)) :
    S.K v 0 = (LocalGroup.K m.F).comap m.e.toMonoidHom := by
  ext g; exact (m.mem_K 0 g).symm

variable (S) in
/-- The local inputs of the nonabelian layer. -/
def localInput : NonabelianLayer.LocalInput S.X.θ S.factors S.admSet where
  K v := S.K v 0
  good := S.adm
  no_finiteIndex v hv := NonabelianLayer.no_finiteIndex_of_equiv (S.md v hv).e fun H _ =>
    LocalGroup.eq_top_of_finiteIndex H
  maximal v hv := by
    rw [K_eq (S.md v hv)]; exact NonabelianLayer.maximal_of_equiv _ LocalGroup.maximal_K
  normal_eq_top v hv := by
    rw [K_eq (S.md v hv)]
    exact NonabelianLayer.normal_eq_top_of_equiv _ fun N _ hK =>
      LocalGroup.eq_top_of_normal_of_un N (hK (LocalGroup.un_mem_cong.2 LocalGroup.Sm.one))
  tail U hU := by
    obtain ⟨l, hl⟩ := exists_Km_le hU
    obtain ⟨T, hT⟩ := S.supp l
    exact ⟨T, fun v hv g hg => hl (incl_mem_Km (by rwa [hT v hv]))⟩
  moving := S.moving

theorem ext' : NonabelianLayer.Ext S.X.θ :=
  ⟨S.X.surjective_θ, S.isOpenMap, S.X.compact_C, NonabelianLayer.sep_of_basis S.X.basisE⟩

/-- The layer in the form used by `LayerWindow`. -/
abbrev lyr (L : NonabelianLayer.Data S.X.θ S.factors (fun v => S.K v 0) S.admSet) :
    LayerWindow.Lyr S.X.E S.X.A :=
  ⟨S.X.θ, S.X.surjective_θ, L.Φ, L.nonab, L.I, L.i₀, L.f, L.joint, L.α, L.α_spec⟩

theorem false_of_layer (L : NonabelianLayer.Data S.X.θ S.factors (fun v => S.K v 0) S.admSet) : False := by
  classical
  let m : ∀ i : L.Q, Model (S.Gv i) (S.K i) := fun i => S.md i ((S.admSet_spec _ L.admQ).2 i i.2)
  let D := S.P.decomp L.Q (G := fun i => LocalGroup.G (m i).F) fun i => (m i).e
  obtain ⟨l, hl⟩ := exists_Km_le ((lyr L).innerAt_mem_nhds S.isOpenMap L.open_inner)
  obtain ⟨a, d, h⟩ := S.raise l L.Q
  choose lev hle hn hsz using h
  have hsub : ∀ n, S.Km (lev n) ≤ S.Km l := fun n x hx =>
    mem_Km.2 fun v => S.K_anti v (hle n v) (mem_Km.1 hx v)
  have hcut : ∀ l' x, x ∈ S.Km l' → S.P.cut L.Q x ∈ S.Km l' := fun l' x hx =>
    mem_Km.2 (S.P.forall_cut (fun w g => g ∈ S.K w (S.ex l' w)) (fun _ _ => one_mem _)
      fun w _ => mem_Km.1 hx w)
  obtain ⟨A, B, -, -, hA, hB⟩ := exists_linear hsz
  have hexp : ∀ n : ℕ, exp (A + B * n) = exp A * exp B ^ n := fun n => by
    rw [exp_add, mul_comm B, exp_nat_mul]
  refine not_hasFamily (S.crit _ L.admQ) L.nonab (LayerWindow.Frame.hasFamily (D := D)
    (loc := fun i => LocalGroup.loc2 (m i).F (m i).odd) (ι := S.j)
    { nonempty := (S.admSet_spec _ L.admQ).1.to_subtype
      hm := LayerWindow.matches_of_dense (lyr L) S.j S.X.compact_C L.f_open
        (L.open_stab.preimage S.cont) S.dense
      split := fun x => ((S.P.mem_iff_split L.Q (MulAction.stabilizer S.X.A L.i₀)
        (fun v g => g ∈ S.K v 0) L.split x).trans (and_congr_left' ?_))
      pr_mem := fun g i => ((m i).mem_K 0 _).2 (S.j_mem g i)
      Kfix := S.Km l
      inner := hl
      normal := fun g x hx => (level l).norm' (mem_Kc.2 (S.P.forall_cut
        (fun w g => g ∈ S.K w 0) (fun _ _ => one_mem _) fun w _ => S.j_mem g w)) hx
      cont := fun i y => ?_
      lev := lev
      H := fun n => AbelianLayer.pre S.j (S.Km (lev n))
      fin := fun n => ((level _).index_le dense').1
      H_out := fun n g hg => hcut _ _ (hsub n hg)
      H_in := fun n g hg i => LocalGroup.cong_anti (hn n i i.2) (((m i).mem_K _ _).2 (mem_Km.1 hg i))
      good_spec := fun n t ht => ?_
      B := exp A
      R := exp B
      R_nonneg := (exp_pos _).le
      size_le := fun n => (exp_le_exp.2 (hA n)).trans (hexp n).le
      index_le := fun n => (Nat.cast_le.2 ((level _).index_le dense').2).trans
        ((hB n).trans (hexp n).le) })
  · exact ⟨fun h i => ((m i).mem_K 0 _).2 (h i i.2), fun h v hv => ((m ⟨v, hv⟩).mem_K 0 _).1 (h ⟨v, hv⟩)⟩
  · have hev := (lyr L).eventually_trivial S.X.compact_C L.f_open
      (L.open_stab.preimage S.cont) y
    have : ((lyr L).innerAt (y • L.i₀) : Set S.X.A) ∈ 𝓝 (1 : S.X.A) := by
      have := S.isOpenMap.image_mem_nhds hev
      rw [map_one] at this
      refine mem_of_superset this ?_
      rintro _ ⟨e, he, rfl⟩
      exact ⟨e, ⟨1, by rw [map_one]; exact he⟩, rfl⟩
    obtain ⟨l', hl'⟩ := exists_Km_le this
    exact ⟨S.ex l' i, fun g hg => hl' (ι_mem_Km (m i) le_rfl hg)⟩
  · obtain ⟨ht, s, hs, v, hv, hsh⟩ := S.good_spec _ L.admQ _ t ht
    exact ⟨mem_Km.2 ht, s, hs.eq.symm, ⟨v, hv⟩, hsh⟩

variable (S) in
/-- **Sections 9 and 10.** The kernel is trivial. -/
theorem ker_eq_bot : S.X.C = ⊥ := by
  by_contra hC
  obtain ⟨L⟩ := NonabelianLayer.nonempty_data ext' S.localInput hC S.perfect
  exact false_of_layer L

end Sys

end

end Layers
