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

-- These proofs unfold definitions of the Tau Ceti library that are not exposed.
import all TauCeti.Algebra.Algebra.Opposite
import all TauCeti.Algebra.CentralSimple.Bimodule
import all TauCeti.Algebra.CentralSimple.Degree
import all TauCeti.Algebra.CentralSimple.Subfield
public import CubicKernel.Base
public import CubicKernel.Metaplectic.Kill
public import CubicKernel.Metaplectic.Dec

@[expose] public section

/-!
# The product formula on the torus of an embedded cyclic cubic field
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero IsDedekindDomain NumberField Polynomial CubicKernel.Defs CubicKernel.Core CubicKernel.Arith
open CubicKernel.Core.BN (Pl vl Abv Sm Nr Cyc3 Spl)
open TauCeti (BaseChangeModule)
open scoped TensorProduct
open Classical

/-! ### Embedding -/

theorem exists_embD {D : Type} [DivisionRing D] [Algebra ℚ D] {f : ℚ[X]} (hf : BN.Irr3 f)
    {L : Type} [Field L] [Algebra ℚ L] (hL : Module.finrank ℚ L = 3) {θ : L}
    (hθ : aeval θ f = 0) {x : D} (hx : aeval x f = 0) : Nonempty (L →ₐ[ℚ] D) :=
  ⟨(liftD f x hx).comp (BN.equivR hf hL θ hθ).symm.toAlgHom⟩

theorem aeval_shP_D {D : Type} [DivisionRing D] [Algebra ℚ D] (a b : ℤ) {x : D}
    (h : cub ((shA a : ℤ) : D) (shB a b) (shC b) x = 0) : aeval x (shP a b) = 0 := by
  rw [shP, BN.cpoly]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_intCast,
    map_ofNat]
  simp only [cub, shA, shB, shC] at h
  push_cast at h
  rw [← h]
  simp only [neg_mul, sub_eq_add_neg, neg_neg, add_assoc]

theorem no_root_shP {a b : ℤ} (hf : BN.Irr3 (shP a b)) (z : ℚ) :
    cub ((shA a : ℤ) : ℚ) (shB a b) (shC b) z ≠ 0 := fun h => by
  rw [cub_sh, ← aeval_shP] at h
  have h1 : (shP a b).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hf.irr h)
  rw [hf.deg] at h1; omega

theorem exists_embC {Z : Setup} (hE : Embed Z) (E : CycF)
    (h : ∀ v, Z.Ram v → InertMod v.prime (shA E.a) (shB E.a E.b) (shC E.b)) :
    Nonempty (E.L →ₐ[ℚ] Z.D) :=
  let ⟨_, hx⟩ := hE _ _ _ (no_root_shP E.irr) h
  exists_embD E.irr E.cyc.rank E.aeval_θ (aeval_shP_D _ _ hx)

/-! ### Transfer of depth -/

theorem abv_self (v : Place) : Abv v.prime v := abv_iff_dvd.2 dvd_rfl

theorem eq_of_abv {v w : Place} (h : Abv v.prime w) : w = v :=
  prime_injective ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1
    (abv_iff_dvd.1 h))

theorem sm_prime {v : Place} {k : ℕ} {r : ℚ} : Sm v.prime k r ↔ VDeep v k (r : Kv v) := by
  have key : vl v r ≤ vl v (v.prime : ℚ) ^ k ↔ VDeep v k (r : Kv v) := by
    rw [← valued_ratCast, ← valued_ratCast, Rat.cast_natCast, valued_prime, ← exp_nsmul]
    simp [VDeep]
  refine ⟨fun h => key.1 (h v (abv_self v)), fun h w hw => ?_⟩
  obtain rfl := eq_of_abv hw
  exact key.2 h

theorem sm_prime_of {K : Type} [Field K] [NumberField K] {m k : ℕ} {x : K} (h : Sm m k x)
    {v : Place} (hv : Abv m v) : Sm v.prime k x := fun w hw => by
  have hw' : Abv m w := (BN.abv_under (K := ℚ) w).1 (by
    have := (BN.abv_under (K := ℚ) w).2 hw
    rwa [show w.under (𝓞 ℚ) = v from eq_of_abv this])
  refine (h w hw').trans (pow_le_pow_left' ?_ k)
  obtain ⟨n, hn⟩ := abv_iff_dvd.1 hv
  rw [hn, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' (BN.vl_natCast_le w n)

theorem finite_not_sm {K : Type} [Field K] [NumberField K] (x : K) :
    {v : Place | ¬ Sm v.prime 0 x}.Finite :=
  ((BN.finite_not_le_one x).image (und ℚ)).subset fun v hv => by
    simp only [Set.mem_ofPred_eq, Sm, not_forall, pow_zero] at hv
    obtain ⟨w, hw, h⟩ := hv
    exact ⟨w, h, eq_of_abv ((BN.abv_under (K := ℚ) w).2 hw)⟩

theorem CycF.sm_trace (E : CycF) {m k : ℕ} {x : E.L} (h : Sm m k x) :
    Sm m k (Algebra.trace ℚ E.L x) := by
  rw [← BN.sm_algebraMap_iff (L := E.L), E.trace_eq]
  exact (h.add (h.aut E.σ)).add ((h.aut E.σ).aut E.σ)

theorem exists_dual (E : CycF) : ∃ b d : Fin 3 → E.L,
    ∀ x, x = ∑ i, Algebra.trace ℚ E.L (x * b i) • d i := by
  let b := Module.finBasisOfFinrankEq ℚ E.L E.cyc.rank
  exact ⟨b, b.traceDual, fun x => by
    conv_lhs => rw [← b.traceDual.sum_repr x]
    simp⟩

theorem exists_loss {Z : Setup} {E : CycF} (f : E.L →ₐ[ℚ] Z.D) :
    ∃ l : Place → ℕ, {v | l v ≠ 0}.Finite ∧
      ∀ v (k : ℕ) (x : E.L), Sm v.prime (k + l v) x → Dp v k (Z.loc v (f x)) := by
  obtain ⟨b, d, hbd⟩ := exists_dual E
  have key : ∀ (v : Place) (j n k : ℕ), (∀ i, Sm v.prime 0 ((v.prime : E.L) ^ j * b i)) →
      (∀ i, Dp v (-n) (Z.loc v (f (d i)))) → ∀ x, Sm v.prime (k + (n + j)) x →
      Dp v k (Z.loc v (f x)) := fun v j n k hj hn x hx => by
    rw [hbd x, map_sum, map_sum]
    refine dp_sum _ fun i _ => ?_
    rw [map_smul, loc_smul]
    rw [← add_assoc] at hx
    have := Dp.smul (sm_prime.1 (E.sm_trace (BN.Sm.mul_bd (prime_prime v).ne_zero hx (hj i))))
      (hn i)
    convert this using 1; push_cast; ring
  have ex : ∀ v : Place, ∃ l : ℕ, ((∀ i, Sm v.prime 0 (b i)) →
      (∀ i, Dp v 0 (Z.loc v (f (d i)))) → l = 0) ∧
      ∀ (k : ℕ) x, Sm v.prime (k + l) x → Dp v k (Z.loc v (f x)) := fun v => by
    by_cases h : (∀ i, Sm v.prime 0 (b i)) ∧ ∀ i, Dp v 0 (Z.loc v (f (d i)))
    · exact ⟨0, fun _ _ => rfl, fun k => key v 0 0 k (by simpa using h.1)
        (by simpa using h.2)⟩
    obtain ⟨j, hj⟩ := BN.exists_sm_mul_all (prime_prime v).ne_zero b
    obtain ⟨n, hn⟩ := BN.exists_bound Finset.univ
      (fun i (n : ℕ) => Dp v (-n) (Z.loc v (f (d i))))
      (fun i a c hac H => H.mono (by omega)) fun i _ => exists_dp _
    exact ⟨n + j, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun k => key v j n k hj
      fun i => hn i (Finset.mem_univ i)⟩
  choose l hl hl' using ex
  refine ⟨l, ((Set.finite_iUnion fun i => finite_not_sm (b i)).union
    (Set.finite_iUnion fun i => finite_not_dp (f (d i)))).subset fun v hv => ?_, hl'⟩
  by_contra hc
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_not] at hc
  exact hv (hl v hc.1 hc.2)

/-! ### Diagonalization -/

section Diag

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [IsCubic D] {L : Type} [Field L]
  [Algebra ℚ L]

theorem exists_eig (f : L →ₐ[ℚ] D) (hL : Module.finrank ℚ L = 3) (τ : Fin 3 → L →ₐ[ℚ] L)
    {θ : L} (hθ : Function.Injective fun i => τ i θ) :
    ∃ ρ : D →ₐ[ℚ] Matrix (Fin 3) (Fin 3) L, ∀ y, ρ (f y) = Matrix.diagonal fun i => τ i y := by
  choose u hu using fun i => exists_conj_emb (f.comp (τ i)) f
  have hu' : ∀ i y, f y * u i = u i * f (τ i y) := fun i y => by
    rw [hu i y, mul_assoc, Units.inv_mul, mul_one]; rfl
  let A := BaseChangeModule.algEquivEnd f (hL.trans deg_eq_three.symm)
  let e : D →ₐ[ℚ] Module.End L (BaseChangeModule f) :=
    (A.toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  let b : Fin 3 → BaseChangeModule f := fun i => BaseChangeModule.of f (u i)
  have hb : ∀ i y, e (f y) (b i) = τ i y • b i := fun i y => by
    change ((1 : L) ⊗ₜ[ℚ] f y) • BaseChangeModule.of f (u i) = _
    rw [BaseChangeModule.smul_of, map_one, mul_one, hu']
    exact (BaseChangeModule.lsmul_of f _ _).symm
  have hli : LinearIndependent L b :=
    Module.End.eigenvectors_linearIndependent' (e (f θ)) _ hθ b fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (hb i θ), fun h =>
        (u i).ne_zero ((BaseChangeModule.of f).map_eq_zero_iff.1 h)⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by rw [finrank_bcm f hL]; simp)
  have hB : ∀ i, B i = b i := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨((LinearMap.toMatrixAlgEquiv B).toAlgHom.restrictScalars ℚ).comp e, fun y => ?_⟩
  change LinearMap.toMatrix B B (e (f y)) = _
  ext i j
  rw [LinearMap.toMatrix_apply, hB, hb, ← hB, map_smul, B.repr_self, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

end Diag

theorem exists_sl_conj {F : Type} [Field F] (u : (Matrix (Fin 3) (Fin 3) F)ˣ) :
    ∃ z : SL3 F, ∀ (d : Fin 3 → F) (g h : SL3 F), mat h = Matrix.diagonal d →
      mat g = u * Matrix.diagonal d * ↑u⁻¹ → g = z * h * z⁻¹ := by
  let δ : F := (↑u⁻¹ : Matrix (Fin 3) (Fin 3) F).det
  let Δ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![δ, 1, 1]
  have hdet : ((u : Matrix (Fin 3) (Fin 3) F) * Δ).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [show (![δ, 1, 1] : Fin 3 → F) 0 * ![δ, 1, 1] 1 * ![δ, 1, 1] 2 = δ by simp, ← Matrix.det_mul,
      Units.mul_inv, Matrix.det_one]
  let z : SL3 F := ⟨_, hdet⟩
  have hz : mat z = u * Δ := rfl
  refine ⟨z, fun d g h hh hg => eq_mul_inv_of_mul_eq (sl_ext ?_)⟩
  rw [mat_mul, mat_mul, hz, hg, hh, mul_assoc, ← mul_assoc (↑u⁻¹ : Matrix (Fin 3) (Fin 3) F),
    Units.inv_mul, one_mul, mul_assoc, mul_assoc, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

theorem CycF.cj_inj_moved (E : CycF) {θ : E.L} (h : E.σ θ ≠ θ) :
    Function.Injective fun i => E.cj i θ := by
  have h2 : E.σ (E.σ θ) ≠ θ := fun e => h (by have := E.cyc.cube θ; rwa [e] at this)
  have h3 : E.σ (E.σ θ) ≠ E.σ θ := fun e => h (E.σ.injective e)
  intro i j e
  fin_cases i <;> fin_cases j
  exacts [rfl, absurd e.symm h, absurd e.symm h2, absurd e h, rfl, absurd e.symm h3,
    absurd e h2, absurd e h3, rfl]

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- The element of `G(ℚ)` attached to `σ x / x`. -/
def tg {E : CycF} (f : E.L →ₐ[ℚ] Z.D) (x : E.Lˣ) : Z.G :=
  mkG (f (E.rt x)) (by rw [nrdQ_emb f E.cyc.rank, E.norm_rt])

theorem lval_tg {E : CycF} (f : E.L →ₐ[ℚ] Z.D) (v : Place) (x : E.Lˣ) :
    Z.lval (Z.toLoc v (tg f x)) = Z.loc v (f (E.rt x)) := rfl

theorem commute_tg {E : CycF} (f : E.L →ₐ[ℚ] Z.D) (x y : E.Lˣ) : Commute (tg f x) (tg f y) :=
  Subtype.ext (Units.ext (show f _ * f _ = f _ * f _ by rw [← map_mul, ← map_mul, mul_comm]))

theorem exists_conj_tg {E : CycF} (f : E.L →ₐ[ℚ] Z.D) {v : Place} (hv : ¬ Z.Ram v)
    (s : Sp E v) : ∃ (z : SL3 (Kv v)) (a b : E.Lˣ → (Kv v)ˣ), ∀ x,
      (mdl hv).e (Z.toLoc v (tg f x)) = z * d3 (a x) (b x) * z⁻¹ ∧
      ent (a x) (b x) = rt3 fun i => s.u i x := by
  obtain ⟨θ, hθ⟩ := E.cyc.exists_moved
  obtain ⟨ρ, hρ⟩ := exists_eig f E.cyc.rank (fun i => (E.cj i).toAlgHom) (E.cj_inj_moved hθ)
  obtain ⟨u, hu⟩ := exists_conj ((s.φ 0).mapMatrix.comp ρ) (restrictHom (mdl hv).ψ)
  obtain ⟨z, hz⟩ := exists_sl_conj u
  have key : ∀ x, ∃ a b, (mdl hv).e (Z.toLoc v (tg f x)) = z * d3 a b * z⁻¹ ∧
      ent a b = rt3 fun i => s.u i x := fun x => by
    let d : Fin 3 → Kv v := fun i => s.u i (E.rt x)
    have h1 : (s.φ 0).mapMatrix.comp ρ (f (E.rt x)) = Matrix.diagonal d := by
      rw [AlgHom.comp_apply, hρ]
      change (Matrix.diagonal _).map _ = _
      rw [Matrix.diagonal_map (map_zero _)]
      exact congrArg _ (funext fun i => (s.φ_eq i _).symm)
    have h2 : mat ((mdl hv).e (Z.toLoc v (tg f x))) = u * Matrix.diagonal d * ↑u⁻¹ := by
      rw [← h1, ← hu]; exact (mdl hv).e_eq _
    have hd : d 0 * d 1 * d 2 = 1 := by
      have := det_mat ((mdl hv).e (Z.toLoc v (tg f x)))
      rwa [h2, Matrix.det_units_conj, Matrix.det_diagonal, Fin.prod_univ_three] at this
    obtain ⟨a, b, e1, e2⟩ := exists_d3 (g := dg d hd) rfl
    refine ⟨a, b, hz d _ _ (by rw [← e1]; rfl) h2, ?_⟩
    rw [← s.u_rt]
    exact funext fun i => Units.ext (congrFun e2 i).symm
  choose a b hab using key
  exact ⟨z, a, b, hab⟩

namespace PQ

variable (P : PQ X q) [NeZero q]

/-- The symbol at `v`, zero at ramified places. -/
def cz (v : Place) : (Kv v)ˣ → (Kv v)ˣ → ZMod q := if hv : Z.Ram v then fun _ _ => 0 else P.sy hv

theorem cz_eq {v : Place} (hv : ¬ Z.Ram v) : P.cz v = P.sy hv := dif_neg hv

theorem cz_ram {v : Place} (hv : Z.Ram v) : SymZ (P.cz v) := fun _ _ => by rw [cz, dif_pos hv]

theorem sym_cz (v : Place) : Sym (P.cz v) := by
  by_cases hv : Z.Ram v
  · rw [cz, dif_pos hv]; exact sym_zero
  · rw [P.cz_eq hv]; exact Cov.sym

theorem lc_tg {E : CycF} (f : E.L →ₐ[ℚ] Z.D) {v : Place} (hv : ¬ Z.Ram v) (s : Sp E v)
    (x y : E.Lˣ) : P.lc v (Z.toLoc v (tg f x)) (Z.toLoc v (tg f y)) = s.term (P.cz v) x y := by
  obtain ⟨z, a, b, h⟩ := exists_conj_tg f hv s
  rw [lc, ← jm_e hv, ← jm_e hv, (h x).1, (h y).1, map_mul, map_mul, map_mul, map_mul, map_inv,
    Cov.cm_conj ((d3_commute _ _ _ _).map _), P.cz_eq hv]
  refine (Cov.pm_d3 (C := P.cov) (j := jm X hv) _ _ _ _).trans ?_
  rw [(h x).2, (h y).2, (Cov.sym (C := P.cov) (j := jm X hv)).torus, ← s.u_aa]; rfl

/-- The product formula on an embedded torus. -/
theorem exists_recip (hA : X.Api) {E : CycF} (f : E.L →ₐ[ℚ] Z.D) :
    ∃ R : Recip E q P.cz, R.ram = AM.ramS Z := by
  obtain ⟨l, hl, hdp⟩ := exists_loss f
  let bad := hl.toFinset ∪ (finite_dvd P.lev_ne).toFinset
  obtain ⟨K, hK⟩ := BN.exists_bound (AM.ramS Z ∪ bad)
    (fun v K => P.lev.factorization v.prime + l v ≤ K) (fun _ _ _ h H => H.trans h)
    fun _ _ => ⟨_, le_rfl⟩
  refine ⟨⟨AM.ramS Z, bad, K + 1, Nat.succ_ne_zero _, P.sym_cz, ?_⟩, rfl⟩
  intro m _ hm x y hx hy v hv hvm hbad h0
  have deep : ∀ x : E.Lˣ, Nr m (K + 1) (x : E.L) → ∀ w, Abv m w →
      Z.toLoc w (tg f x) ∈ P.Kl w := fun x hx w hw => by
    rw [Kl, mem_Ksub, lval_tg, ← map_one (Z.loc w), ← map_sub, ← map_one f, ← map_sub]
    by_cases hb : w ∈ AM.ramS Z ∪ bad
    · exact hdp w _ _ ((sm_prime_of (E.nr_rt (Nat.succ_ne_zero _) hx) hw).mono
        ((hK w hb).trans (Nat.le_succ _)))
    · simp only [bad, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
        not_not] at hb
      rw [Nat.factorization_eq_zero_of_not_dvd hb.2.2]
      have := hdp w 0 _ ((sm_prime_of (E.nr_rt (Nat.succ_ne_zero _) hx) hw).mono
        (by rw [hb.2.1]; exact Nat.zero_le _))
      exact this
  have hc := commute_tg f x y
  have hram : ∀ w, Z.Ram w → Abv m w := fun w hw => hm w (AM.mem_ramS.2 hw)
  have hvr : ¬ Z.Ram v := fun h => hvm (hram v h)
  obtain ⟨T, hT, hT₀, hTK⟩ := P.exists_supp (g := tg f x) (h := tg f y)
    (fun w hw => ⟨deep x hx w (hram w hw), deep y hy w (hram w hw)⟩) {v}
  have hsum := P.sum_lc hA hc T hT hTK
  rw [Finset.sum_eq_single_of_mem v (hT₀ v (Finset.mem_singleton_self v) hvr),
    P.lc_tg f hvr (sp hv)] at hsum
  · exact hsum
  intro w hw e
  by_cases hwm : Abv m w
  · exact P.lc_of_Kl (deep x hx w hwm) (deep y hy w hwm) (hc.map _)
  by_cases hs : Spl ℚ E.L w
  · rw [P.lc_tg f (hT w hw) (sp hs)]; exact h0 w hs e hwm
  have hwb : w ∉ bad := fun h => ((hbad w h).resolve_left e).elim hwm hs
  simp only [bad, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
    not_not] at hwb
  have unit : ∀ x : E.Lˣ, Z.toLoc w (tg f x) ∈ P.Kl w := fun x => by
    rw [P.Kl_eq hwb.2, mem_Ksub0, lval_tg]
    have := hdp w 0 (E.rt x) (by
      rw [hwb.1]
      refine fun W hW => ?_
      have hW' : und ℚ W = w := eq_of_abv ((BN.abv_under (K := ℚ) W).2 hW)
      rw [E.vl_rt (hW' ▸ hs), pow_zero])
    exact this
  exact P.lc_of_Kl (unit x) (unit y) (hc.map _)

theorem false' (P : PQ X q) (hA : X.Api) (hE : Embed Z) : False := by
  have := kill_all P.prime P.sym_cz (AM.ramS Z) (fun v hv => P.cz_ram (AM.mem_ramS.1 hv))
    fun T hT => by
      obtain ⟨E, hI, hS⟩ := exists_cycF (AM.ramS Z) T hT
      obtain ⟨f⟩ := exists_embC hE E fun v hv => hI v (AM.mem_ramS.2 hv)
      exact ⟨E, hS, P.exists_recip hA f⟩
  obtain ⟨L⟩ := P.nonempty_lsec fun v hv => by rw [← P.cz_eq hv]; exact this v

  exact L.false hA

end PQ

end CubicKernel.Layers.NC

namespace CubicKernel.Layers

/-- No nontrivial quotient of the congruence kernel is central. -/
theorem noCentral : CubicKernel.Core.Contract.NoCentral := fun _ hB hE _ X N hN hc => by
  by_contra hne
  obtain ⟨q, ⟨P⟩⟩ := NC.exists_pq (hB.2.2.2 X).2 hN hc hne
  have := P.nz
  exact P.false' (hB.2.2.2 X).2 hE

end CubicKernel.Layers

end
