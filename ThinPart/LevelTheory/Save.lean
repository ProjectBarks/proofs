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

public import ThinPart.LevelTheory.LocRed
public import ThinPart.LevelTheory.RegWit
public import ThinPart.LevelTheory.SaveOf

@[expose] public section

set_option linter.all false

/-!
# The saving on the level from the core
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix Real NumberField Place ThinPart Shared
open LieArith (regTest regTest_map SBr autGroup sbrAt)
open OrbitGeom (displ trProf)
open scoped Classical

noncomputable section

/-- The constants attached to a dimension `D`. -/
structure DimC (D : ℕ) where
  N : ℕ
  C₀ : ℝ
  p₀ : ℕ
  hN : 0 < N
  hC : 0 ≤ C₀
  int : ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {c : Bracket D K}
    (hc : IsSemisimple c), 0 < D → ∀ {g : (Mat D K)ˣ}, g ∈ autGroup c →
    regTest c (SBr.nr ⟨c, hc⟩) g ≠ 0 → IsIntegral ℤ (g : Mat D K) →
    IsIntegral ℤ (sTest N c (SBr.nr ⟨c, hc⟩) g)
  size : ∀ {c : Bracket D ℂ} (hc : IsSemisimple c), 0 < D → ∀ {g : (Mat D ℂ)ˣ}, g ∈ autGroup c →
    regTest c (SBr.nr ⟨c, hc⟩) g ≠ 0 → ∀ s : ℝ, 0 ≤ s →
    (∀ k : ℕ, ‖((g : Mat D ℂ) ^ k).trace‖ ≤ exp (s + k * s)) →
    ‖sTest N c (SBr.nr ⟨c, hc⟩) g‖ ≤ exp (C₀ + sExp D * s)
  good : ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p₀ < p → Site.GoodF D F p

theorem nonempty_dimC (D : ℕ) : Nonempty (DimC D) :=
  let ⟨N, C₀, hN, hC, h1, h2⟩ := exists_sTest D
  let ⟨p₀, h3⟩ := Site.large_goodF D
  ⟨⟨N, C₀, p₀, hN, hC, h1, h2, h3⟩⟩

/-- The cost of the primes excluded in dimension `D`. -/
def DimC.cost {D : ℕ} (Q : DimC D) (n e : ℕ) : ℝ :=
  Q.C₀ + sExp D * (n * (e + 1)) + log Q.p₀.factorial

theorem DimC.cost_nonneg {D : ℕ} (Q : DimC D) (n e : ℕ) : 0 ≤ Q.cost n e := by
  have := Q.hC; have := log_natCast_nonneg Q.p₀.factorial; unfold DimC.cost; positivity

theorem logN_le_sum {K : Type} [Field K] [NumberField K] {a : 𝓞 K} (ha : a ≠ 0)
    (s : (K →+* ℂ) → ℝ) (h : ∀ σ, ‖σ (a : K)‖ ≤ exp (s σ)) : logN a ≤ ∑ σ, s σ := by
  have := one_le_norm_prod_emb ha
  rw [logN, ← norm_prod_emb, log_le_iff_le_exp (by linarith), exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => h σ

theorem one_le_ordv {K : Type} [Field K] [NumberField K] {v : Plc K} {a : 𝓞 K} (ha : a ≠ 0)
    (h : a ∈ v.asIdeal) : 1 ≤ ordv v a := by
  have h1 := ((ofVal_ofPrime v).ds_ord (a := (a : K)) (by simpa using ha)).1 (ds_of_mem h)
  rw [ord_coe v ha] at h1
  exact_mod_cast h1

/-- The cost of the primes above small rational primes or dividing `a`. -/
theorem sum_excl_le {K : Type} [Field K] [NumberField K] (p₀ : ℕ) {a : 𝓞 K} (ha : a ≠ 0)
    (t : Finset (Plc K)) {f : Plc K → Prop} {_ : DecidablePred f}
    (hf : ∀ v, f v → ¬ (p₀ < chr v ∧ a ∉ v.asIdeal)) :
    ∑ v ∈ t.filter f, logq v ≤ Module.finrank ℚ K * log p₀.factorial + logN a := by
  have hs : ∀ v ∈ t.filter f, ¬ (p₀ < chr v ∧ a ∉ v.asIdeal) := fun v hv => hf v (mem_filter.1 hv).2
  generalize t.filter f = s at hs ⊢
  have h1 := sum_small_le (p₀ := p₀) (s.filter fun v => chr v ≤ p₀)
    fun v hv => (mem_filter.1 hv).2
  have h2 := sum_ordv_le ha (s.filter fun v => a ∈ v.asIdeal)
  refine le_trans ?_ (add_le_add h1 h2)
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have h0 : 0 ≤ log (Ideal.absNorm v.asIdeal) := logq_nonneg v
  by_cases h : a ∈ v.asIdeal
  · have : logq v ≤ ordv v a * logq v :=
      le_mul_of_one_le_left h0 (by exact_mod_cast one_le_ordv ha h)
    rw [ite_eq_left h]; split_ifs <;> linarith
  · rw [ite_eq_right h, ite_eq_left (not_lt.1 fun h' => hs v hv ⟨h', h⟩), add_zero]; rfl

variable {A : Amb} {P : Arith A}

theorem exists_aut_map (r : Rat P) (g : P.Γ) (σ : P.k →+* ℂ) :
    ∃ u : (Mat P.D ℂ)ˣ, u ∈ autGroup (P.ck.map σ) ∧ (u : Mat P.D ℂ) = (r.σ g).map σ :=
  exists_aut ⟨LieArith.preserves_map σ (r.aut g),
    ((Group.isUnit g).map r.σ).map σ.mapMatrix⟩

/-- The scaled test of a regular element is a nonzero integer of controlled norm. -/
theorem DimC.exists_int (Q : DimC P.D) (r : Rat P) {g : P.Γ} {e : ℕ} {x : A.G} {R : ℝ}
    (hR : 0 ≤ R) (hx : displ (g : A.G) x ≤ R) (ht : regTest P.ck (nrP P) (r.σ (g ^ e)) ≠ 0)
    (hi : IsIntegral ℤ (r.σ (g ^ e))) :
    ∃ a : 𝓞 P.k, a ≠ 0 ∧ (a : P.k) = sTest Q.N P.ck (nrP P) (r.σ (g ^ e)) ∧
      logN a ≤ (Q.C₀ + sExp P.D * (A.n * (e + 1))) * (R + P.deg) := by
  have hmap : ∀ σ : P.k →+* ℂ, regTest (P.ck.map σ) (nrP P) ((r.σ (g ^ e)).map σ) ≠ 0 :=
    fun σ => by rw [regTest_map P.simple.2.1]; exact (map_ne_zero σ).2 ht
  have hint : IsIntegral ℤ (sTest Q.N P.ck (nrP P) (r.σ (g ^ e))) := by
    let σ : P.k →+* ℂ := pl0 P
    obtain ⟨u, hu, eu⟩ := exists_aut_map r (g ^ e) σ
    have hnr : SBr.nr ⟨P.ck.map σ, LieArith.isSemisimple_map σ P.simple.2.1⟩ = nrP P :=
      nr_eq_nrP ht σ
    have := Q.int (LieArith.isSemisimple_map σ P.simple.2.1) P.simple.1 hu
      (by rw [hnr, eu]; exact hmap σ)
      (by rw [eu]; exact hi.map (σ.mapMatrix (m := Fin P.D)).toIntAlgHom)
    rw [hnr, eu, sTest_map P.simple.2.1] at this
    exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 this
  let a : 𝓞 P.k := ⟨_, hint⟩
  have ha' : (a : P.k) = sTest Q.N P.ck (nrP P) (r.σ (g ^ e)) := rfl
  have ha : a ≠ 0 := fun h => (sTest_ne Q.hN _ _ _).2 ht (by rw [← ha', h]; simp)
  refine ⟨a, ha, ha', ?_⟩
  obtain ⟨Qc⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  have heR : (0 : ℝ) ≤ e * R := by positivity
  have h1 := logN_le_sum ha (fun σ => Q.C₀ + sExp P.D * trProf P.pr (e * R) σ) fun σ => by
    obtain ⟨u, hu, eu⟩ := exists_aut_map r (g ^ e) σ
    have hnr : SBr.nr ⟨P.ck.map σ, LieArith.isSemisimple_map σ P.simple.2.1⟩ = nrP P :=
      nr_eq_nrP ht σ
    have := Q.size (LieArith.isSemisimple_map σ P.simple.2.1) P.simple.1 hu
      (by rw [hnr, eu]; exact hmap σ) (trProf P.pr (e * R) σ) (OrbitGeom.trProf_nonneg _ heR σ) fun k => by
        have hd : displ (((g ^ e) ^ k : P.Γ) : A.G) x ≤ k * (e * R) := by
          rw [Subgroup.coe_pow, Subgroup.coe_pow]
          exact displ_pow_le (displ_pow_le hx e) k
        have := OrbitGeom.tr_le_of Qc r hd σ
        rw [map_pow] at this
        rw [eu, ← RingHom.mapMatrix_apply, ← map_pow]
        rw [show (σ.mapMatrix (r.σ (g ^ e) ^ k)).trace = σ (r.σ (g ^ e) ^ k).trace from
          (AddMonoidHom.map_trace σ _).symm]
        refine this.trans (exp_le_exp.2 ?_)
        unfold trProf
        have : (0 : ℝ) ≤ k * A.n := by positivity
        split_ifs <;> linarith
    rwa [hnr, eu, sTest_map P.simple.2.1] at this
  rw [sum_add_distrib, sum_const, card_univ, NumberField.Embeddings.card, nsmul_eq_mul,
    ← mul_sum] at h1
  refine h1.trans ?_
  have h2 := OrbitGeom.sum_trProf_le (GapTheory.multFree P) heR
  have hdeg := P.one_le_deg
  have hD : (0 : ℝ) ≤ A.n := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h3 : ∑ σ, trProf P.pr (e * R) σ ≤ A.n * (e + 1) * (R + P.deg) := by
    refine h2.trans ?_
    change _ * P.deg + _ ≤ _
    have := mul_nonneg (mul_nonneg hD he) (zero_le_one.trans hdeg)
    have := mul_nonneg hD hR
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (sExp P.D))
  have h5 := mul_nonneg Q.hC hR
  change P.deg * _ + _ ≤ _
  linarith

/-- The top-layer bound at one good prime. -/
theorem top_at {r : Rat P} {e : ℕ} {E : ℝ} (C : Core r e E) {v : Plc P.k} (hv : v ∈ C.S)
    (hb : v ∉ C.bad) (hF : Site.GoodF P.D (Res (ofPrime v)) (chr v)) {ι : Type} [Fintype ι]
    (t : ι → C.X) (i : ι) (ht : ¬ (ofPrime v).Ds 1 (regTest P.ck (nrP P) (C.rep (t i))))
    {n : ℕ} (hn : P.D ≤ n) (l : List (Plc P.k)) (hl : v ∉ l) (H : Subgroup C.X)
    (hS : Stable (gen t) H) (hN : (CoreX.sys C).W l ⊓ (CoreX.sys C).sh v ≤ H)
    (hH : H ≤ (CoreX.sys C).W l) :
    TopB ((CoreX.sys C).W l) H (gen t) (1 - (charPar (n * n) e (4 ^ (n * n) * n.factorial) 4).α)
      (charPar (n * n) e (4 ^ (n * n) * n.factorial) 4).κ
      ((charPar (n * n) e (4 ^ (n * n) * n.factorial) 4).β * logq v) := by
  have h0 := (CoreX.sys C).index_sh hv
  rw [CoreX.sys_sh C hv] at hN h0
  have := C.sh_normal v hv
  have hD : P.D ≤ chr v := (hF P.simple.1).1.le
  let S : Site (CoreX.lat C) P.ck v := ⟨P.simple.2.1, C.isLattice.1, C.isLattice.2, C.br_mem,
    fun g => (C.real g).1, C.dual v hv hb⟩
  have hW : ∀ u, UnipAt C.L v P.ck u → ∃ x ∈ (CoreX.sys C).W l, AgreeAt C.L v 1 (C.rep x) u :=
    fun u hu => by
      obtain ⟨x, hx, ex⟩ := C.full v hv hb u hu
      exact ⟨x, (CoreX.mem_W C).2 fun w hw hwS => hx w hwS fun e => hl (e ▸ hw), ex⟩
  have hfull : ∀ u, UnipAt C.L v P.ck u → ∃ x, AgreeAt C.L v 1 (C.rep x) u := fun u hu =>
    let ⟨x, _, ex⟩ := hW u hu; ⟨x, ex⟩
  have hB := S.charB hF P.simple.1 (C.plus v hv hb) hfull (nrP_le P) (noMoreP_nrP P) ht
  have hker : (Site.φ (CoreX.lat C) v).ker = C.cg v 1 := Site.ker_φ.trans (CoreX.cg_eq C v 1).symm
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hq
  have hq8 : (8 : ℝ) ≤ q := by
    rw [hq]; exact_mod_cast (hF P.simple.1).2.1.le.trans (chr_le v)
  have hlq : logq v = log q := rfl
  have hq0 : 0 < q := by linarith
  refine topB_of_charB (φ := Site.φ (CoreX.lat C) v) (γ := t i)
    (Subgroup.subset_closure (Set.mem_range_self i)) hS (by positivity) (by norm_num) (logq_nonneg v)
    ?_ ?_ ?_ ⟨fun j => (hB.1 j).trans (by gcongr; norm_num), hB.2⟩ ?_ hN hH ?_ ?_ fun h w hw => ?_
  · have : log q ≤ log (((q - 1) / 2) ^ 2) := log_le_log hq0 (by nlinarith)
    rw [log_pow] at this
    rw [hlq, ← le_log_iff_exp_le (by linarith)]
    push_cast at this; linarith
  · rw [hlq, exp_log hq0]; linarith
  · have h1 : (H.map (Site.φ (CoreX.lat C) v)).index ≤
        Ideal.absNorm v.asIdeal ^ (n * n) := by
      refine (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)).trans ?_
      rw [Nat.card_eq_fintype_card]
      exact Site.card_grp_le.trans (Nat.pow_le_pow_right (lt_of_lt_of_le two_pos (two_le_absNorm v))
        (Nat.mul_le_mul hn hn))
    rw [hlq, ← log_pow]
    refine log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) ?_
    rw [hq]; exact_mod_cast h1
  · exact S.gen' hD (C.plus v hv hb) hfull _ fun g hg => by
      obtain ⟨x, hx, ex⟩ := S.exists_unip hD hW _ hg
      exact ⟨x, hx, Site.ρ_inj ex⟩
  · exact fun h => h0 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_index_of_le
      (hker ▸ C.sh_le v hv)))
  · rw [hker]; exact C.sh_idx v hv hb
  · have : w ∈ H ⊔ C.sh v := by
      rw [C.absorb v hv hb H (S.agree_of_map hD h hfull)]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
    exact mul_mem hy (hN ⟨(Subgroup.mul_mem_cancel_left _ (hH hy)).1 hw, hz⟩)

/-- The top-layer input. -/
theorem topC (A : Amb) {e : ℕ} (he : 0 < e) : TopC A e := by
  let Q : ∀ d : Fin (A.n + 1), DimC d := fun d => (nonempty_dimC d).some
  refine ⟨witProbe A he, charPar (A.n * A.n) e (4 ^ (A.n * A.n) * A.n.factorial) 4,
    ∑ d, (Q d).cost A.n e, 0, sum_nonneg fun d _ => (Q d).cost_nonneg A.n e, le_rfl,
    fun P r u hu => ?_⟩
  obtain ⟨hlap, ht⟩ := mul_ne_zero_iff.1 hu
  refine ⟨hlap, fun R hR x hx _ E C => ?_⟩
  let u' : Fin (A.n + 1) → P.Γ := u
  let d : Fin (A.n + 1) := ⟨P.D, Nat.lt_succ_of_le (GapTheory.dim_le_n P)⟩
  have hrep : C.rep (CoreX.lift C (u' 0)) = r.σ (u' 0 ^ e) := CoreX.rep_lift C _
  have hi : IsIntegral ℤ (r.σ (u' 0 ^ e)) := hrep ▸ isIntegral_trans _
    (LieArith.isIntegral_of_preserves C.isLattice.1 C.isLattice.2 (C.stab _))
  obtain ⟨a, ha, ha', hloga⟩ := (Q d).exists_int r hR (hx (0 : Fin (A.n + 1))) ht hi
  refine ⟨fun v => (Q d).p₀ < chr v ∧ a ∉ v.asIdeal, ?_, fun v hv hg l hl H hS hN hH => ?_⟩
  · have hdeg := P.one_le_deg
    have hK : (Q d).cost A.n e ≤ ∑ d, (Q d).cost A.n e :=
      single_le_sum (f := fun d => (Q d).cost A.n e) (fun d _ => (Q d).cost_nonneg A.n e)
        (mem_univ d)
    have hK' := mul_le_mul_of_nonneg_right hK (show 0 ≤ R + P.deg by linarith)
    refine (sum_excl_le (Q d).p₀ ha _ fun v hv => hv.2).trans ?_
    have h4 := mul_nonneg (log_natCast_nonneg (Q d).p₀.factorial) hR
    rw [show (Q d).cost A.n e = (Q d).C₀ + sExp P.D * (A.n * (e + 1)) +
      log (Q d).p₀.factorial from rfl] at hK'
    change P.deg * _ + _ ≤ _
    linarith
  · refine top_at C hv hg.1 ((Q d).good _ _ hg.2.1) _ (0 : Fin (A.n + 1)) (fun h => ?_)
      (GapTheory.dim_le_n P) l hl H hS hN hH
    refine not_ds_of_notMem hg.2.2 ?_
    rw [ha', sTest_eq]
    rw [hrep] at h
    have hN0 : (ofPrime v).Ds 0 (((Q d).N : P.k) ^ hdeg (nrP P + 1)) :=
      ds_zero_iff.2 (pow_mem (natCast_mem _ _) _)
    exact (hN0.mul h).mono (by omega)

end

end LevelTheory.Loc

/-- **Saving from the core.** -/
theorem LevelTheory.save (A : Shared.Amb) (h : Shared.CoreC A) : Shared.SaveC A :=
  LevelTheory.save_of_top A h fun _ he => LevelTheory.Loc.topC A he
