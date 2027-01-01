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

public import FunctionFieldKernel.Defs.Bridge
public import FunctionFieldKernel.Defs.InfNorm
public import FunctionFieldKernel.Algebra.Main
public import FunctionFieldKernel.Group.Main

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended. Nothing in the proof
depends on this module.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

section
/-! ## 0. The norm, the group and the places -/

open Polynomial IsDedekindDomain
open KernelCore FunctionFieldKernel


namespace Sanity.Basic

section Alg
variable {R : Type} [CommRing R] {a b : R}

/-- `nrd` is the reduced norm: `x * conj x = nrd x`. -/
theorem mul_star_eq (x : Quat a b) : x * star x = algebraMap R _ (nrd x) := by
  ext <;> simp [nrd, QuaternionAlgebra.algebraMap_eq] <;> ring

/-- `trd` is the reduced trace: `x + conj x = trd x`. -/
theorem add_star_eq (x : Quat a b) : x + star x = algebraMap R _ (2 * x.re) := by
  ext <;> simp [QuaternionAlgebra.algebraMap_eq] <;> ring

/-- The Cayley–Hamilton equation. -/
theorem charpoly_eq (x : Quat a b) :
    x * x = algebraMap R _ (2 * x.re) * x - algebraMap R _ (nrd x) := by
  ext <;> simp [nrd, QuaternionAlgebra.algebraMap_eq] <;> ring

/-- Stix–Vdovina (arXiv:1304.5549, §3.1): the splitting `Z ↦ [[0,c],[1,0]]`,
`F ↦ diag(s, -s)` with `s² = b`. -/
def svBasis (c s : R) : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) R) c 0 (s ^ 2) where
  i := !![0, c; 1, 0]
  j := !![s, 0; 0, -s]
  k := !![0, c; 1, 0] * !![s, 0; 0, -s]
  i_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  i_mul_j := rfl
  j_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Under that splitting `nrd` is the determinant, so `SL1` is `SL_2`. -/
theorem det_eq_nrd (c s : R) (x : Quat c (s ^ 2)) :
    ((svBasis c s).liftHom x).det = nrd x := by
  rw [Matrix.det_fin_two]
  simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, svBasis, nrd,
    Matrix.algebraMap_matrix_apply]
  ring

end Alg

section Fld
variable {K : Type} [Field K] {a b : K}

/-- `Aniso` says exactly that every nonzero element is invertible. -/
theorem aniso_iff : Aniso a b ↔ ∀ x : Quat a b, x ≠ 0 → IsUnit x := by
  constructor
  · intro h x hx
    have hn : nrd x ≠ 0 := fun e => hx (h x e)
    refine ⟨⟨x, (nrd x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, mul_star_eq, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ hn, one_smul]
    · rw [smul_mul_assoc]
      rw [star_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · intro h x hx
    by_contra hne
    obtain ⟨u, rfl⟩ := h x hne
    have := KernelCore.nrd_mul (u : Quat a b) ↑u⁻¹
    rw [Units.mul_inv, hx, zero_mul] at this
    simp [nrd] at this

/-- Every element of norm one is a member of `SL1`, with inverse its conjugate. -/
theorem sl1_spec (x : Quat a b) (h : nrd x = 1) :
    ∃ g : SL1 a b, g.val = x ∧ (g⁻¹).val = star x := ⟨⟨x, h⟩, rfl, rfl⟩

/-- If `b` is a square, the algebra is split in the sense of `¬ Aniso`. -/
theorem not_aniso_of_sq (a s : K) : ¬ Aniso a (s ^ 2) := by
  intro h
  have := congrArg QuaternionAlgebra.imJ (h ⟨s, 0, 1, 0⟩ (by simp [nrd]))
  simp at this

end Fld

section Glob
variable {F : Type} [Field F] {a b : RatFunc F}

/-- The extra `star x ∈ O_S` clause of `gammaW` is automatic for every element of any
order of a division algebra: `star x = trd x - x` and `trd x` lies in `F[T]`. -/
theorem star_mem_of_order {O : Submodule F[X] (Quat a b)} (hO : IsOrder O) (hD : Aniso a b)
    {x : Quat a b} (hx : x ∈ O) : star x ∈ O := by
  by_cases hsc : x = algebraMap (RatFunc F) _ x.re
  · have : star x = x := by
      rw [hsc]; ext <;> simp [QuaternionAlgebra.algebraMap_eq]
    rwa [this]
  obtain ⟨f, hf, hfx⟩ := IsIntegral.of_mem_of_fg (O.toSubalgebra hO.one_mem fun x y hx hy => hO.mul_mem x hx y hy) hO.fg x hx
  set g : (RatFunc F)[X] := X ^ 2 - C (2 * x.re) * X + C (nrd x) with hg
  have hdeg : g.natDegree = 2 := by rw [hg]; compute_degree!
  have hmon : g.Monic := by
    rw [Monic, leadingCoeff, hdeg, hg]; simp
  have hgx : aeval x g = 0 := by
    simp only [hg, map_add, map_sub, map_mul, aeval_X, aeval_C, sq]
    rw [charpoly_eq, map_mul]; abel
  have hirr : Irreducible g := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge (by omega),
      roots_eq_zero_iff_not_isRoot hmon.ne_zero]
    intro r hr
    have hr' : r ^ 2 - 2 * x.re * r + nrd x = 0 := by simpa [hg] using hr
    set y : Quat a b := x - algebraMap (RatFunc F) _ r with hy
    have hny : nrd y = 0 := by
      have : nrd y = nrd x - 2 * x.re * r + r ^ 2 := by
        simp [hy, nrd, QuaternionAlgebra.algebraMap_eq]; ring
      rw [this]; linear_combination hr'
    have := sub_eq_zero.mp (hD y hny)
    apply hsc
    rw [this]; simp [QuaternionAlgebra.algebraMap_eq]
  have hmin : g = minpoly (RatFunc F) x := minpoly.eq_of_irreducible_of_monic hirr hgx hmon
  have hdvd : g ∣ f.map (algebraMap F[X] (RatFunc F)) := by
    rw [hmin]; apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hfx
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc F) hf hdvd
  rw [hmon.leadingCoeff, C_1, mul_one] at hg'
  have hc : algebraMap F[X] (RatFunc F) (-(g'.coeff 1)) = 2 * x.re := by
    rw [map_neg, ← coeff_map, hg', hg]; simp
  have : star x = (-(g'.coeff 1)) • (1 : Quat a b) - x := by
    rw [← algebraMap_smul (RatFunc F), hc, ← Algebra.algebraMap_eq_smul_one, ← add_star_eq]
    abel
  rw [this]
  exact O.sub_mem (O.smul_mem _ hO.one_mem) hx

/-- Hence `gammaW` is exactly the set of norm-one elements of `O_S`. -/
theorem mem_gammaW_iff {O : Submodule F[X] (Quat a b)} (hO : IsOrder O) (hD : Aniso a b)
    {W : Set (Place F)} (g : SL1 a b) : g ∈ gammaW hO W ↔ InOS O W g.val := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨s, hs, hx⟩ := h
  refine ⟨s, hs, ?_⟩
  have : s • star g.val = star (s • g.val) := by ext <;> simp
  rw [this]; exact star_mem_of_order hO hD hx

/-- `expo` is the exponent of `v` in the ideal `I`. -/
theorem pow_dvd_iff_expo (v : Place F) {I : Ideal F[X]} (hI : I ≠ ⊥) (n : ℕ) :
    I ≤ v.asIdeal ^ n ↔ n ≤ expo v I := by
  have hne : I ≠ 0 := hI
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hne]
  simp [FunctionFieldKernel.expo]

/-- `vinf` is the degree valuation. -/
theorem inf_val (p : F[X]) (hp : p ≠ 0) :
    vinf F (algebraMap F[X] (RatFunc F) p) = WithZero.exp (p.natDegree : ℤ) := by
  classical
  exact RatFunc.inftyValuation.polynomial F hp

/-- Every place of `F(T)` is `∞` or exactly one `Place`. -/
theorem all_places {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (RatFunc F) Γ₀) [v.IsTrivialOn F] [v.IsNontrivial] :
    Xor (v.IsEquiv (vinf F)) (∃! u : Place F, v.IsEquiv (u.valuation (RatFunc F))) := by
  classical
  exact RatFunc.valuation_isEquiv_infty_or_adic

end Glob

end Sanity.Basic

end

section
namespace Sanity.Meaning

open KernelCore KernelCore.Bridge Filter Topology
open scoped WithZero

noncomputable section


/-! ## 1. The domain of fields -/

/-- Every power `q = p ^ n`, `n ≥ 1`, is the cardinality of a finite field in `Type` of
characteristic `p`. -/
theorem field_of_power (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), ringChar F = p ∧ Nat.card F = p ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨GaloisField p n, inferInstance, inferInstance, ringChar.eq _ p, GaloisField.card p n hn⟩

/-- Conversely, every finite field has cardinality a positive power of its characteristic. -/
theorem power_of_field (F : Type) [Field F] [Finite F] :
    ∃ n : ℕ, 0 < n ∧ Nat.card F = ringChar F ^ n := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, h⟩ := FiniteField.card F (ringChar F)
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, h]⟩

/-- `F : Type` loses nothing: a finite field in any universe has a copy in `Type` with the
same characteristic and cardinality. -/
theorem small_field.{u} (F : Type u) [Field F] [Finite F] :
    ∃ (E : Type) (_ : Field E) (_ : Finite E),
      ringChar E = ringChar F ∧ Nat.card E = Nat.card F ∧ Nonempty (E ≃+* F) := by
  have := Fintype.ofFinite F
  obtain ⟨n, hp, h⟩ := FiniteField.card F (ringChar F)
  obtain ⟨E, _, _, hc, hcard⟩ := field_of_power _ hp n n.ne_zero
  have := Fintype.ofFinite E
  have hcard' : Nat.card E = Nat.card F := by rw [hcard, Nat.card_eq_fintype_card (α := F), h]
  exact ⟨E, inferInstance, inferInstance, hc, hcard',
    ⟨FiniteField.ringEquivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard')⟩⟩

/-- `B : Type` loses nothing: every four-dimensional central division algebra in any universe
is some `(a, b)_k`. -/
theorem present_any_universe.{u} {F : Type} [Field F] (W : FunctionFieldKernel.WitnessAt F)
    (B : Type u) [DivisionRing B] [Algebra (RatFunc F) B] [Algebra.IsCentral (RatFunc F) B]
    (h4 : Module.finrank (RatFunc F) B = 4) :
    ∃ a b : RatFunc F, Aniso a b ∧ Nonempty (B ≃ₐ[RatFunc F] Quat a b) := by
  have : FiniteDimensional (RatFunc F) B := Module.finite_of_finrank_pos (by omega)
  have : Small.{0} B := Module.Finite.small (RatFunc F) B
  let e : Shrink.{0} B ≃ₐ[RatFunc F] B := Shrink.algEquiv (RatFunc F) B
  have : Algebra.IsCentral (RatFunc F) (Shrink.{0} B) := ⟨fun x hx => by
    obtain ⟨k, hk⟩ := Algebra.IsCentral.out (K := RatFunc F) (D := B) (x := e x)
      ((MulEquivClass.apply_mem_center_iff e).mpr hx)
    exact ⟨k, e.injective (by simpa using hk)⟩⟩
  obtain ⟨a, b, h, ⟨f⟩⟩ := W.present (Shrink.{0} B) (e.toLinearEquiv.finrank_eq.trans h4)
  exact ⟨a, b, h, ⟨e.symm.trans f⟩⟩

/-! ## 2. Algebras and splitting -/

section Generic

variable {K : Type} [Field K] {a b : K}

/-- `Aniso a b` says exactly that `(a, b)_K` is a division algebra. -/
theorem aniso_iff_division : Aniso a b ↔ ∀ x : Quat a b, x ≠ 0 → IsUnit x :=
  ⟨fun h x hx => KernelCore.Algebra.isUnit_iff_nrd.2 fun e => hx (h x e),
    fun h x e => by_contra fun hx => KernelCore.Algebra.isUnit_iff_nrd.1 (h x hx) e⟩

/-- `¬ Aniso a b` says exactly that `(a, b)_K ≅ M₂(K)`. -/
theorem not_aniso_iff_split [NeZero (2 : K)] (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ Aniso a b ↔ Nonempty (Quat a b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  rw [KernelCore.Algebra.aniso_iff ha hb, not_not, KernelCore.Algebra.splits_iff_equiv ha hb]

/-- Under every splitting the reduced norm is the determinant. -/
theorem nrd_eq_det [NeZero (2 : K)] (e : Quat a b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : Quat a b) :
    nrd x = (e x).det := (KernelCore.Algebra.equiv_det e x).symm

end Generic

variable {F : Type} [Field F] [Finite F] [GoodF F]

/-- `¬ Q.Ram v` says that `D_v ≅ M₂(k_v)`. -/
theorem not_ram_iff (Q : FunctionFieldKernel.Alg F) (v : FunctionFieldKernel.Place F) :
    ¬ Q.Ram v ↔ Nonempty (Q.Dv v ≃ₐ[FunctionFieldKernel.Kv v] Matrix (Fin 2) (Fin 2) (FunctionFieldKernel.Kv v)) :=
  have : NeZero (2 : FunctionFieldKernel.Kv v) := neZeroTwoKv (k := RatFunc F) v
  not_aniso_iff_split ((map_ne_zero _).2 (KernelCore.Algebra.aniso_left Q.aniso))
    ((map_ne_zero _).2 (KernelCore.Algebra.aniso_right Q.aniso))

/-- `¬ Q.RamInf` says that `D_∞ ≅ M₂(k_∞)`. -/
theorem not_ramInf_iff (Q : FunctionFieldKernel.Alg F) :
    ¬ Q.RamInf ↔ Nonempty (Quat (FunctionFieldKernel.toInf F Q.a) (FunctionFieldKernel.toInf F Q.b) ≃ₐ[
      FunctionFieldKernel.Kinf F] Matrix (Fin 2) (Fin 2) (FunctionFieldKernel.Kinf F)) :=
  have : NeZero (2 : FunctionFieldKernel.Kinf F) := neZeroTwoInf (k := RatFunc F)
  not_aniso_iff_split ((map_ne_zero _).2 (KernelCore.Algebra.aniso_left Q.aniso))
    ((map_ne_zero _).2 (KernelCore.Algebra.aniso_right Q.aniso))

/-! ## 3. Places -/

/-- `ord_∞ = -deg`. -/
theorem ordInf_eq {x : RatFunc F} (hx : x ≠ 0) :
    -WithZero.log (FunctionFieldKernel.vinf F x) = -x.intDegree := by
  classical
  change -WithZero.log (RatFunc.inftyValuationDef F x) = _
  rw [RatFunc.inftyValuation_of_ne_zero F hx, WithZero.log_exp]

/-- Every finite place is generated by exactly one monic irreducible polynomial. -/
theorem existsUnique_gen (v : FunctionFieldKernel.Place F) :
    ∃! P : Polynomial F, P.Monic ∧ Irreducible P ∧ v.asIdeal = Ideal.span {P} := by
  classical
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  change v.asIdeal = Ideal.span {g} at hg
  have h0 : g ≠ 0 := by rintro rfl; exact v.ne_bot (by simpa using hg)
  have hpr : Prime g := (Ideal.span_singleton_prime h0).1 (hg ▸ v.isPrime)
  have hn : v.asIdeal = Ideal.span {normalize g} :=
    hg.trans (Ideal.span_singleton_eq_span_singleton.2 (associated_normalize g))
  refine ⟨normalize g, ⟨Polynomial.monic_normalize h0,
    (associated_normalize g).irreducible hpr.irreducible, hn⟩, fun P ⟨hm, _, hP⟩ => ?_⟩
  exact Polynomial.eq_of_monic_of_associated hm (Polynomial.monic_normalize h0)
    (Ideal.span_singleton_eq_span_singleton.1 (hP.symm.trans hn))

/-- The place generated by `P`. -/
def placeOf {P : Polynomial F} (hP : Irreducible P) : FunctionFieldKernel.Place F :=
  (exists_place P hP).choose

theorem placeOf_eq {P : Polynomial F} (hP : Irreducible P) :
    (placeOf hP).asIdeal = Ideal.span {P} := (exists_place P hP).choose_spec

/-- The finite sets of places containing `{∞, P}` at which `D` splits are exactly the sets
`{∞} ∪ S` with `S` in scope containing `P`. -/
theorem inScope_iff (Q : FunctionFieldKernel.Alg F) (v : FunctionFieldKernel.Place F) (S : Finset (FunctionFieldKernel.Place F)) :
    (¬ Q.RamInf ∧ ¬ Q.Ram v ∧ v ∈ S ∧ ∀ w ∈ S, ¬ Q.Ram w) ↔ v ∈ S ∧ Q.InScope S :=
  ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h3, h1, ⟨v, h3⟩, h4⟩, fun ⟨h3, h1, _, h4⟩ => ⟨h1, h4 v h3, h3, h4⟩⟩

/-- The case `{∞, P}`. -/
theorem inScope_singleton (Q : FunctionFieldKernel.Alg F) (v : FunctionFieldKernel.Place F) :
    Q.InScope {v} ↔ ¬ Q.RamInf ∧ ¬ Q.Ram v := by
  simp [FunctionFieldKernel.Alg.InScope]

/-- Admissible sets of every positive finite size exist. -/
theorem exists_inScope_card (Q : FunctionFieldKernel.Alg F) (hQ : ¬ Q.RamInf) (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset (FunctionFieldKernel.Place F), S.card = n ∧ Q.InScope S := by
  classical
  let R := (KernelCore.Algebra.finiteRam (alg Q)).toFinset
  have key : ∀ m : ℕ, ∃ S : Finset (FunctionFieldKernel.Place F), S.card = m ∧ ∀ w ∈ S, ¬ Q.Ram w := by
    intro m
    induction m with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨S, hS, h⟩ := ih
      obtain ⟨w, hw, -⟩ := KernelCore.Algebra.exists_odd_notMem (Fc := RatFunc F) (S ∪ R)
      refine ⟨insert w S, Finset.card_insert_of_notMem (fun h' => hw (Finset.mem_union_left _ h')) |>.trans (by rw [hS]), ?_⟩
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact fun hr => hw (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hr))
      · exact h u hu
  obtain ⟨S, hS, h⟩ := key n
  exact ⟨S, hS, hQ, Finset.card_pos.1 (hS ▸ hn), h⟩

/-! ## 4. `O[1/P]`, `Γ` and `Γ(c)` -/

variable {a b : RatFunc F} {P : Polynomial F}

/-- Denominators supported on `{P}` divide a power of `P`. -/
theorem supp_dvd_pow (hP : Irreducible P) {s : Polynomial F}
    (hs : FunctionFieldKernel.Supp ({placeOf hP} : Set (FunctionFieldKernel.Place F)) s) :
    ∃ n : ℕ, s ∣ P ^ n := by
  classical
  have key : ∀ s : Polynomial F, s ≠ 0 → (∀ r, Irreducible r → r ∣ s → r ∣ P) →
      ∃ n : ℕ, s ∣ P ^ n := by
    intro s
    induction s using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => absurd rfl h
    | unit u hu => exact fun _ _ => ⟨0, hu.dvd⟩
    | mul x r _ hr ih =>
      intro _ h
      obtain ⟨n, hn⟩ := ih (right_ne_zero_of_mul ‹_›) fun t ht hd => h t ht (hd.mul_left r)
      exact ⟨n + 1, by rw [pow_succ']; exact mul_dvd_mul (h r hr (dvd_mul_right r x)) hn⟩
  refine key s hs.1 fun r hr hd => ?_
  have := hs.2 (placeOf hr) (by rw [placeOf_eq]; exact Ideal.mem_span_singleton.2 hd)
  rw [Set.mem_singleton_iff] at this
  rw [← Ideal.mem_span_singleton, ← placeOf_eq hr, this, placeOf_eq]
  exact Ideal.mem_span_singleton_self P

theorem supp_pow (hP : Irreducible P) (n : ℕ) :
    FunctionFieldKernel.Supp ({placeOf hP} : Set (FunctionFieldKernel.Place F)) (P ^ n) := by
  refine ⟨pow_ne_zero n hP.ne_zero, fun w hw => ?_⟩
  have hle : (placeOf hP).asIdeal ≤ w.asIdeal := by
    rw [placeOf_eq, Ideal.span_singleton_le_iff_mem]
    exact w.isPrime.mem_of_pow_mem n hw
  exact (IsDedekindDomain.HeightOneSpectrum.ext
    ((placeOf hP).isMaximal.eq_of_le w.isPrime.ne_top hle)).symm

theorem exists_supp_iff (hP : Irreducible P) (M : Submodule (Polynomial F) (Quat a b))
    (x : Quat a b) :
    (∃ s : Polynomial F, FunctionFieldKernel.Supp ({placeOf hP} : Set (FunctionFieldKernel.Place F)) s ∧
      s • x ∈ M) ↔ ∃ n : ℕ, (P ^ n) • x ∈ M := by
  refine ⟨fun ⟨s, hs, hx⟩ => ?_, fun ⟨n, hn⟩ => ⟨_, supp_pow hP n, hn⟩⟩
  obtain ⟨n, t, ht⟩ := supp_dvd_pow hP hs
  exact ⟨n, by rw [ht, mul_comm, mul_smul]; exact M.smul_mem t hx⟩

/-- `InOS O {P} x` says exactly `x ∈ O[1/P]`. -/
theorem inOS_iff_away (hP : Irreducible P) (O : Submodule (Polynomial F) (Quat a b))
    (x : Quat a b) :
    FunctionFieldKernel.InOS O ({placeOf hP} : Set (FunctionFieldKernel.Place F)) x ↔ ∃ n : ℕ, (P ^ n) • x ∈ O :=
  exists_supp_iff hP O x

/-- `InIOS O {P} (c) x` says exactly `x ∈ c O[1/P]`. -/
theorem inIOS_iff_away (hP : Irreducible P) (O : Submodule (Polynomial F) (Quat a b))
    {c : Polynomial F} (hc : c ≠ 0) (x : Quat a b) :
    FunctionFieldKernel.InIOS O ({placeOf hP} : Set (FunctionFieldKernel.Place F)) (Ideal.span {c}) x ↔
      ∃ y, (∃ n : ℕ, (P ^ n) • y ∈ O) ∧ x = c • y := by
  have hc' : algebraMap (Polynomial F) (RatFunc F) c ≠ 0 := by simpa using hc
  have hsm : ∀ y : Quat a b, c • y = algebraMap (Polynomial F) (RatFunc F) c • y :=
    fun y => (algebraMap_smul (RatFunc F) c y).symm
  change (∃ s, _ ∧ s • x ∈ Ideal.span {c} • O) ↔ _
  rw [exists_supp_iff hP]
  simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨n, z, hz, e⟩
    refine ⟨(algebraMap (Polynomial F) (RatFunc F) c)⁻¹ • x, ⟨n, ?_⟩, ?_⟩
    · have : (P ^ n) • (algebraMap (Polynomial F) (RatFunc F) c)⁻¹ • x = z := by
        rw [smul_comm, ← e, hsm, inv_smul_smul₀ hc']
      rwa [this]
    · rw [hsm, smul_inv_smul₀ hc']
  · rintro ⟨y, ⟨n, hn⟩, rfl⟩
    exact ⟨n, _, hn, smul_comm _ _ _⟩

/-- `Γ` is exactly `{g ∈ O[1/P] | nrd g = 1}`. -/
theorem gamma_literal (hP : Irreducible P) {O : Submodule (Polynomial F) (Quat a b)}
    (hO : FunctionFieldKernel.IsOrder O) (x : Quat a b) :
    (∃ g ∈ FunctionFieldKernel.gammaW hO ({placeOf hP} : Set (FunctionFieldKernel.Place F)), g.val = x) ↔
      (∃ n : ℕ, (P ^ n) • x ∈ O) ∧ nrd x = 1 := by
  have key : ∀ g : SL1 a b, g ∈ FunctionFieldKernel.gammaW hO ({placeOf hP} : Set (FunctionFieldKernel.Place F)) ↔
      ∃ n : ℕ, (P ^ n) • g.val ∈ O := fun g =>
    (KernelCore.Algebra.mem_gammaW_iff (isOrder_iff.2 hO)).trans (inOS_iff_away hP O _)
  exact ⟨fun ⟨g, hg, e⟩ => e ▸ ⟨(key g).1 hg, g.norm_eq⟩,
    fun ⟨h, hn⟩ => ⟨⟨x, hn⟩, (key _).2 h, rfl⟩⟩

/-- The literal finite-index form of the statement for `S = {∞, P}`. -/
def Literal (hP : Irreducible P) {O : Submodule (Polynomial F) (Quat a b)}
    (hO : FunctionFieldKernel.IsOrder O) : Prop :=
  ∀ H : Subgroup (FunctionFieldKernel.gammaW hO ({placeOf hP} : Set (FunctionFieldKernel.Place F))),
    Finite (_ ⧸ H) → ∃ c : Polynomial F, c ≠ 0 ∧ ¬ P ∣ c ∧
      ∀ g : FunctionFieldKernel.gammaW hO ({placeOf hP} : Set (FunctionFieldKernel.Place F)),
        (∃ y, (∃ n : ℕ, (P ^ n) • y ∈ O) ∧ (g : SL1 a b).val - 1 = c • y) → g ∈ H

/-- `Setup.CSPPrincipal` is the literal form. -/
theorem cspPrincipal_iff_literal (hP : Irreducible P) (h : Aniso a b)
    {O : Submodule (Polynomial F) (Quat a b)} (hO : FunctionFieldKernel.IsMaxOrder O) :
    (FunctionFieldKernel.Setup.mk ⟨a, b, h⟩ O hO {placeOf hP}).CSPPrincipal ↔ Literal hP hO.1 := by
  have hS : (({placeOf hP} : Finset (FunctionFieldKernel.Place F)) : Set (FunctionFieldKernel.Place F)) =
      {placeOf hP} := Finset.coe_singleton _
  have hc : ∀ c : Polynomial F, (∀ v ∈ ({placeOf hP} : Finset (FunctionFieldKernel.Place F)),
      c ∉ v.asIdeal) ↔ ¬ P ∣ c := fun c => by
    simp only [Finset.mem_singleton, forall_eq, placeOf_eq, Ideal.mem_span_singleton]
  have gen : ∀ (T : Set (FunctionFieldKernel.Place F)), T = {placeOf hP} →
      ((∀ H : Subgroup (FunctionFieldKernel.gammaW hO.1 T), H.FiniteIndex → ∃ c : Polynomial F, c ≠ 0 ∧
        (∀ v ∈ ({placeOf hP} : Finset (FunctionFieldKernel.Place F)), c ∉ v.asIdeal) ∧
          FunctionFieldKernel.congW hO.1 T (Ideal.span {c}) ≤ H) ↔ Literal hP hO.1) := by
    rintro _ rfl
    constructor
    · intro H' H hH
      obtain ⟨c, c0, c1, hle⟩ := H' H Subgroup.finiteIndex_of_finite_quotient
      exact ⟨c, c0, (hc c).1 c1, fun g hg => hle ((inIOS_iff_away hP O c0 _).2 hg)⟩
    · intro H' H hH
      obtain ⟨c, c0, c1, hle⟩ := H' H Subgroup.finite_quotient_of_finiteIndex
      exact ⟨c, c0, (hc c).2 c1, fun g hg => hle g ((inIOS_iff_away hP O c0 _).1 hg)⟩
  exact gen _ hS

/-! ## 5. The completion -/

variable {Z : FunctionFieldKernel.Setup F}

/-- Ideal levels and principal levels give the same property. -/
theorem csp_iff (Z : FunctionFieldKernel.Setup F) : (setup Z).CSP ↔ Z.CSPPrincipal := by
  refine ⟨cspPrincipal, fun h H hH => ?_⟩
  obtain ⟨c, c0, c1, hle⟩ := h H hH
  exact ⟨⟨Ideal.span {c}, fun e => c0 (Ideal.span_singleton_eq_bot.1 e),
    fun v hv hle' => c1 v hv ((Ideal.span_singleton_le_iff_mem _).1 hle')⟩, hle⟩

/-- The kernel is trivial iff `Γ` has the congruence subgroup property. -/
theorem kernel_iff_csp (X : FunctionFieldKernel.Completion Z) : X.C = ⊥ ↔ Z.CSPPrincipal :=
  (KernelCore.Group.C_eq_bot_iff (comp X)).trans (csp_iff Z)

/-- The topology induced on `G(k)` by `Ghat` has the finite-index subgroups of `Γ` as a basis
of neighbourhoods of `1`. -/
theorem induces_arithmetic (X : FunctionFieldKernel.Completion Z) (U : Set Z.G) :
    U ∈ comap X.ι (𝓝 1) ↔ ∃ H : Subgroup Z.Gamma, H.FiniteIndex ∧
      ((↑) '' (H : Set Z.Gamma) : Set Z.G) ⊆ U := by
  constructor
  · rintro ⟨V, hV, hVU⟩
    let W : Set X.E := V ∩ ((KernelCore.Group.K0 (comp X)).comap X.θ : Set X.E)
    have hW : W ∈ 𝓝 (1 : X.E) := inter_mem hV
      (((KernelCore.Group.isOpen_K0 (X := comp X)).preimage X.continuous_θ).mem_nhds
        (((KernelCore.Group.K0 (comp X)).comap X.θ).one_mem))
    obtain ⟨H, hH, hHW⟩ := X.basisE W hW
    exact ⟨H.comap (X.ι.comp Z.Gamma.subtype), KernelCore.Group.finiteIndex_of_isOpen (X := comp X) hH,
      by rintro _ ⟨g, hg, rfl⟩; exact hVU (hHW hg).1⟩
  · rintro ⟨H, hH, hHU⟩
    obtain ⟨V, hV, hVH⟩ := X.universal H hH
    let W : Set X.E := (V : Set X.E) ∩ ((KernelCore.Group.K0 (comp X)).comap X.θ : Set X.E)
    refine ⟨W, inter_mem (hV.mem_nhds V.one_mem)
      (((KernelCore.Group.isOpen_K0 (X := comp X)).preimage X.continuous_θ).mem_nhds
        (((KernelCore.Group.K0 (comp X)).comap X.θ).one_mem)), fun g hg => ?_⟩
    have hgG : g ∈ Z.Gamma := (KernelCore.Group.θ_ι_mem_K0 (X := comp X)).1 hg.2
    exact hHU ⟨⟨g, hgG⟩, (hVH ⟨g, hgG⟩).1 hg.1, rfl⟩

/-- `Ghat` is locally compact and complete for both uniformities. -/
theorem ghat_complete (X : FunctionFieldKernel.Completion Z) :
    @CompleteSpace X.E (IsTopologicalGroup.leftUniformSpace _) ∧
    @CompleteSpace X.E (IsTopologicalGroup.rightUniformSpace _) := by
  have : LocallyCompactSpace X.E :=
    (KernelCore.Group.toExt (comp X)).compact.locallyCompactSpace_of_mem_nhds_of_group (x := 1)
      (((KernelCore.Group.toExt (comp X)).isOpen_Khat _).mem_nhds (one_mem _))
  have hl : @CompleteSpace X.E (IsTopologicalGroup.leftUniformSpace _) := by
    let _ : UniformSpace X.E := IsTopologicalGroup.leftUniformSpace _
    let _ : IsLeftUniformGroup X.E := ⟨rfl⟩
    exact IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace _
  exact ⟨hl, (IsTopologicalGroup.completeSpace_rightUniformSpace_iff_leftUniformSpace _).2 hl⟩

/-- `G(k)` embeds in `Ghat`. -/
theorem iota_injective (X : FunctionFieldKernel.Completion Z) : Function.Injective X.ι := by
  obtain ⟨v, hv, -⟩ := KernelCore.Algebra.exists_odd_notMem (Fc := RatFunc F) Z.S
  intro g h e
  have e' : Z.toLoc v g = Z.toLoc v h := by rw [← X.θ_ι g ⟨v, hv⟩, ← X.θ_ι h ⟨v, hv⟩, e]
  have e2 := congrArg SL1.val e'
  have inj := (algebraMap (RatFunc F) (FunctionFieldKernel.Kv v)).injective
  exact SL1.ext (QuaternionAlgebra.ext (inj (congrArg (·.re) e2)) (inj (congrArg (·.imI) e2))
    (inj (congrArg (·.imJ) e2)) (inj (congrArg (·.imK) e2)))

/-- Congruence subgroups are normal of finite index. -/
theorem cong_normal_finiteIndex (l : Z.Lev) : (Z.cong l).Normal ∧ (Z.cong l).FiniteIndex :=
  ⟨KernelCore.Group.normal_cong (Z := setup Z) l, KernelCore.Group.finiteIndex_cong (Z := setup Z) l⟩

/-! ## 6. The statement read off from `Conclusion ∧ FieldsExist` -/

/-- The statement, for every power `q = p ^ n` and every four-dimensional central division
algebra `B` over `F(T)`. -/
theorem statement (T : FunctionFieldKernel.Conclusion ∧ FunctionFieldKernel.FieldsExist) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Finite F] (n : ℕ), ringChar F = p → Nat.card F = p ^ n →
      Q₀ < p ^ n → p ^ n % 4 = 1 →
      ∀ (B : Type) [DivisionRing B] [Algebra (RatFunc F) B] [Algebra.IsCentral (RatFunc F) B],
        Module.finrank (RatFunc F) B = 4 →
        ∃ (Q : FunctionFieldKernel.Alg F) (_ : B ≃ₐ[RatFunc F] Q.D)
          (O : Submodule (Polynomial F) Q.D) (hO : FunctionFieldKernel.IsMaxOrder O),
          ¬ Q.RamInf → ∀ (P : Polynomial F) (v : FunctionFieldKernel.Place F), P.Monic → Irreducible P →
            v.asIdeal = Ideal.span {P} → ¬ Q.Ram v →
            (∀ S : Finset (FunctionFieldKernel.Place F), v ∈ S → (∀ w ∈ S, ¬ Q.Ram w) →
              Nonempty (FunctionFieldKernel.Completion ⟨Q, O, hO, S⟩) ∧
              ∀ X : FunctionFieldKernel.Completion ⟨Q, O, hO, S⟩, X.C = ⊥) ∧
            ∀ (O' : Submodule (Polynomial F) Q.D) (hO' : FunctionFieldKernel.IsMaxOrder O'),
              FunctionFieldKernel.Setup.CSPPrincipal ⟨Q, O', hO', {v}⟩ := by
  obtain ⟨Q₀, h⟩ := T.1 p hp hp2
  refine ⟨Q₀, fun F _ _ n hc hn hlt h4 B _ _ _ hB => ?_⟩
  obtain ⟨H, W⟩ := h F hc (hn ▸ hlt) (hn ▸ h4)
  obtain ⟨a, b, hab, ⟨e⟩⟩ := W.present B hB
  obtain ⟨O, hO⟩ := W.order ⟨a, b, hab⟩
  refine ⟨⟨a, b, hab⟩, e, O, hO, fun hinf P v _ _ _ hv => ⟨fun S hS hsp => ?_, fun O' hO' => ?_⟩⟩
  · have hsc : FunctionFieldKernel.Alg.InScope ⟨a, b, hab⟩ S := ⟨hinf, ⟨v, hS⟩, hsp⟩
    exact ⟨W.exists_completion ⟨⟨a, b, hab⟩, O, hO, S⟩ hsc, (H ⟨⟨a, b, hab⟩, O, hO, S⟩ hsc).1⟩
  · exact (H ⟨⟨a, b, hab⟩, O', hO', {v}⟩ ⟨hinf, Finset.singleton_nonempty v,
      fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hv⟩).2

/-- The internal statements give the conclusion over every admissible field, without a threshold. -/
theorem threshold_zero (h : Conclusion) (w : Witness) (F : Type) [Field F] [Finite F]
    (h2 : ringChar F ≠ 2) (h4 : Nat.card F % 4 = 1) :
    FunctionFieldKernel.Holds F ∧ FunctionFieldKernel.WitnessAt F :=
  have : GoodF F := ⟨h2, h4⟩
  ⟨holds h, witnessAt w⟩

end

end Sanity.Meaning

end

section
/-! ## 7. The example of Stix–Vdovina (arXiv:1304.5549, §3.1)

`D = (c, t(t-1))` over `F(t)`, `c` a nonsquare constant, "ramifies exactly in `t = 0` and
`t = 1`" and "is unramified at `t = ∞`". -/
open Polynomial IsDedekindDomain
namespace Sanity.Example
open KernelCore KernelCore.Algebra
noncomputable section

theorem aniso_iff {K : Type} [Field K] [NeZero (2 : K)] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Aniso a b ↔ ¬ Splits a b := by
  rw [splits_iff_isotropic ha hb]
  exact ⟨fun h ⟨x, hx, e⟩ => hx (h x e), fun h x e => by_contra fun hx => h ⟨x, hx, e⟩⟩

section

variable {k : Type} [Field k] [FFld k]
theorem two_notMem (v : FP k) : (2 : OInt k) ∉ v.asIdeal := fun h =>
  v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h two_unit_OInt)

theorem sq_ne_pi {v : Place k} (z : Kv v) : Valued.v z ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  intro h
  by_cases hz : Valued.v z = 0
  · rw [hz, zero_pow two_ne_zero] at h; exact WithZero.exp_ne_zero h.symm
  rw [← WithZero.exp_log hz, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
  simp at h; omega

/-- At an odd place, `(a, π)` ramifies when `a` is a nonsquare unit. -/
theorem not_splits_pi {v : Place k} (h2 : ‖(2 : Kv v)‖ = 1) {a w : Kv v} (val_pi : Valued.v w = WithZero.exp (-1 : ℤ)) (ha : ‖a‖ = 1)
    (hsq : ∀ z : Kv v, z ^ 2 ≠ a) : ¬ Splits a w := by
  rintro ⟨x, y, h⟩
  have ha' : Valued.v a = 1 := le_antisymm (KernelCore.Algebra.nle_one_iff.1 ha.le)
    (not_lt.1 fun h' => (KernelCore.Algebra.nlt_one_iff.2 h').ne ha)
  have hay : Valued.v (a * y ^ 2) = Valued.v y ^ 2 := by rw [map_mul, ha', one_mul, map_pow]
  have hxx : Valued.v (x ^ 2) = Valued.v x ^ 2 := map_pow _ _ _
  have hval := congrArg (Valued.v : Valuation (Kv v) _) h
  rcases lt_trichotomy (Valued.v x) (Valued.v y) with hlt | heq | hgt
  · rw [Valuation.map_sub_eq_of_lt_right _ (by
      rw [hay, hxx]; exact pow_lt_pow_left₀ hlt zero_le two_ne_zero), hay] at hval
    exact sq_ne_pi y (hval.trans val_pi)
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at heq
      subst heq
      rw [show w = 0 by simpa using h.symm, map_zero] at val_pi
      exact WithZero.exp_ne_zero val_pi.symm
    have hy2 : Valued.v y ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hy)
    have hx1 : ‖x / y‖ = 1 := by
      have : Valued.v (x / y) = 1 := by rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hy)]
      exact le_antisymm (KernelCore.Algebra.nle_one_iff.2 this.le)
        (not_lt.1 fun h' => (KernelCore.Algebra.nlt_one_iff.1 h').ne this)
    have e : x ^ 2 - a * y ^ 2 = ((x / y) ^ 2 - a) * y ^ 2 := by field_simp
    have hle : ‖(x / y) ^ 2 - a‖ ≤ 1 :=
      KernelCore.Algebra.nsub_le_of (by rw [norm_pow, hx1, one_pow]) ha.le
    rcases hle.lt_or_eq with hlt | heq'
    · obtain ⟨z, hz⟩ := KernelCore.Algebra.exists_sqrt (c := a) (x₀ := x / y)
        (by rwa [norm_mul, h2, hx1, one_mul, one_pow])
      exact hsq z hz
    · have : Valued.v ((x / y) ^ 2 - a) = 1 := le_antisymm (KernelCore.Algebra.nle_one_iff.1 hle)
        (not_lt.1 fun h' => (KernelCore.Algebra.nlt_one_iff.2 h').ne heq')
      rw [e, map_mul, this, one_mul, map_pow] at hval
      exact sq_ne_pi y (hval.trans val_pi)
  · rw [Valuation.map_sub_eq_of_lt_left _ (by
      rw [hay, hxx]; exact pow_lt_pow_left₀ hgt zero_le two_ne_zero), hxx] at hval
    exact sq_ne_pi x (hval.trans val_pi)

variable [RatF k]

/-- The map `F[T] → k`. -/
abbrev pk : Polynomial (Fq k) →+* k :=
  (algebraMap (OInt k) k).comp (RatF.poly (k := k)).toRingHom

theorem prime_lin (r : Fq k) : Prime (ofPoly (X - C r) : OInt k) :=
  (MulEquiv.prime_iff (RatF.poly (k := k))).2 (irreducible_X_sub_C r).prime

/-- The place `t = r`. -/
def pl (r : Fq k) : Place k :=
  ⟨Ideal.span {(ofPoly (X - C r) : OInt k)}, (Ideal.span_singleton_prime (prime_lin r).ne_zero).2
    (prime_lin r), by simpa using (prime_lin r).ne_zero⟩

theorem mem_pl (r : Fq k) {f : Polynomial (Fq k)} :
    (ofPoly f : OInt k) ∈ (pl r).asIdeal ↔ f.eval r = 0 := by
  change (ofPoly f : OInt k) ∈ Ideal.span {(ofPoly (X - C r) : OInt k)} ↔ _
  rw [Ideal.mem_span_singleton, ← IsRoot.def, ← dvd_iff_isRoot]; exact map_dvd_iff RatF.poly

theorem ofPoly_mul (f g : Polynomial (Fq k)) : (ofPoly (f * g) : OInt k) = ofPoly f * ofPoly g :=
  map_mul _ _ _

/-- `t(t-1)`. -/
def bb : Polynomial (Fq k) := (X - C 0) * (X - C 1)

theorem bb_ne : (bb : Polynomial (Fq k)) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

theorem two_norm (v : Place k) : ‖(2 : Kv v)‖ = 1 := by
  rw [← emb_two v]; exact norm_int_eq_one (two_notMem v)

theorem c_ne {c : Fq k} (hc : ¬ IsSquare c) : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩

theorem a_ne {c : Fq k} (hc : ¬ IsSquare c) : (pk (C c) : k) ≠ 0 :=
  int_ne_zero (x := ofPoly (C c)) (by simpa using c_ne hc)

theorem b_ne : (pk bb : k) ≠ 0 := int_ne_zero (x := ofPoly bb) (by simpa using bb_ne)

/-- Ramification at `t = r` when `t(t-1) = (t-r)(t-s)` with `r ≠ s`. -/
theorem ram_at {c : Fq k} (hc : ¬ IsSquare c) {r s : Fq k} (hrs : r ≠ s)
    (hb : (bb : Polynomial (Fq k)) = (X - C r) * (X - C s)) : Ram (pk (C c) : k) (pk bb) (pl r) := by
  have hcv : (ofPoly (C c) : OInt k) ∉ (pl r).asIdeal := by rw [mem_pl]; simpa using c_ne hc
  have hsv : (ofPoly (X - C s) : OInt k) ∉ (pl r).asIdeal := by
    rw [mem_pl]; simpa [sub_eq_zero] using hrs
  refine not_splits_pi (v := pl r) (two_norm (pl r)) ?_ (norm_int_eq_one hcv) fun z hz => hc ?_
  · have h1 := (pl r).intValuation_singleton (prime_lin r).ne_zero rfl
    have h2 : (pl r).intValuation (ofPoly (X - C s)) = 1 :=
      (HeightOneSpectrum.intValuation_eq_one_iff).2 hsv
    refine (val_emb_int (pl r) (ofPoly bb)).trans ?_
    rw [hb, ofPoly_mul, map_mul, h1, h2, mul_one]
  · obtain ⟨y, hy⟩ := (isSquare_emb_iff (two_notMem (pl r)) hcv).1 ⟨z, hz⟩
    obtain ⟨g, rfl⟩ : ∃ g, ofPoly g = y := ⟨_, ofPoly_toPoly y⟩
    have : (ofPoly (g ^ 2 - C c) : OInt k) ∈ (pl r).asIdeal := by simpa [ofPoly] using hy
    rw [mem_pl, eval_sub, sub_eq_zero, eval_C, sq, eval_mul] at this
    exact ⟨_, this.symm⟩

theorem ram_iff' {c : Fq k} (hc : ¬ IsSquare c) (v : Place k) :
    Ram (pk (C c) : k) (pk bb) v ↔ v = pl 0 ∨ v = pl 1 := by
  constructor
  · intro h
    by_contra hn
    have hcv : (ofPoly (C c) : OInt k) ∉ v.asIdeal := fun h =>
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
        (((IsUnit.mk0 _ (c_ne hc)).map C).map (RatF.poly (k := k))))
    have hbv : (ofPoly bb : OInt k) ∉ v.asIdeal := by
      intro h
      apply hn
      have key : ∀ r : Fq k, (ofPoly (X - C r) : OInt k) ∈ v.asIdeal → v = pl r := fun r hr => by
        have hle : (pl r).asIdeal ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hr
        exact HeightOneSpectrum.ext ((pl r).isMaximal.eq_of_le v.isPrime.ne_top hle).symm
      rw [bb, ofPoly_mul] at h
      rcases v.isPrime.mem_or_mem h with h | h
      · exact Or.inl (key 0 h)
      · exact Or.inr (key 1 h)
    exact h (splits_of_units (two_norm v) (norm_int_eq_one hcv) (norm_int_eq_one hbv))
  · rintro (rfl | rfl)
    · exact ram_at hc zero_ne_one rfl
    · exact ram_at hc one_ne_zero (mul_comm _ _)

theorem aniso_loc {c : Fq k} (hc : ¬ IsSquare c) (v : Place k) :
    Aniso (emb v (pk (C c) : k)) (emb v (pk bb)) ↔ v = pl 0 ∨ v = pl 1 :=
  (aniso_iff (emb_ne_zero v (a_ne hc)) (emb_ne_zero v b_ne)).trans (ram_iff' hc v)

theorem norm_two_inf : ‖(2 : Kinf k)‖ = 1 := by
  have h2 : (2 : Fq k) ≠ 0 := Ring.two_ne_zero FFld.odd
  have := vinf_ofPoly (k := k) (C_ne_zero.2 h2)
  rw [natDegree_C, Nat.cast_zero, WithZero.exp_zero] at this
  change vinf k (pk (C 2)) = 1 at this
  rw [map_ofNat, map_ofNat] at this
  rw [← map_ofNat (toInf k) 2]
  exact le_antisymm (norm_toInf_le_one_iff.2 this.le)
    (not_lt.1 fun h => (norm_toInf_lt_one_iff.1 h).ne this)

/-- `t(t-1)` is a square at `∞`. -/
theorem exists_sqrt_inf : ∃ z : Kinf k, z ^ 2 = toInf k (pk bb) := by
  have ht : toInf k (tvar k) ≠ 0 := (_root_.map_ne_zero _).2 tvar_ne_zero
  have h4 : ‖(4 : Kinf k)‖ = 1 := by
    rw [show (4 : Kinf k) = 2 * 2 by norm_num, norm_mul, norm_two_inf, one_mul]
  obtain ⟨z, hz⟩ := exists_sqrt_of_near_one (c := 1 - 1 / toInf k (tvar k)) (by
    rw [sub_sub_cancel_left, norm_neg, h4, norm_div, norm_one, div_lt_one (by positivity)]
    exact one_lt_norm_tvar)
  refine ⟨toInf k (tvar k) * z, ?_⟩
  rw [mul_pow, hz, bb, map_mul, map_mul, map_sub, map_sub, map_sub, map_sub]
  simp only [map_zero, map_one, sub_zero]
  change _ = toInf k (tvar k) * (toInf k (tvar k) - 1)
  field_simp

end

variable {F : Type} [Field F] [Finite F] [GoodF F]

theorem bb_eq : (bb (k := RatFunc F) : F[X]) = X * (X - 1) := by simp [bb]

/-- The algebra `D = (c, t(t-1))` of Stix–Vdovina as an `Alg`. -/
def D {c : F} (hc : ¬ IsSquare c) : FunctionFieldKernel.Alg F where
  a := pk (k := RatFunc F) (C c)
  b := pk (k := RatFunc F) bb
  aniso := (aniso_iff (a_ne (k := RatFunc F) hc) (b_ne (k := RatFunc F))).2 fun hs =>
    ram_at (k := RatFunc F) hc zero_ne_one rfl (splits_map _ hs)

theorem D_a {c : F} (hc : ¬ IsSquare c) : (D hc).a = algebraMap F[X] (RatFunc F) (C c) := rfl

theorem D_b {c : F} (hc : ¬ IsSquare c) :
    (D hc).b = algebraMap F[X] (RatFunc F) (X * (X - 1)) :=
  congrArg (algebraMap F[X] (RatFunc F)) bb_eq

theorem pl_zero : (pl (k := RatFunc F) 0).asIdeal = Ideal.span {(X : F[X])} := by
  change Ideal.span {(X - C 0 : F[X])} = _
  simp

theorem pl_one : (pl (k := RatFunc F) 1).asIdeal = Ideal.span {(X - 1 : F[X])} := by
  change Ideal.span {(X - C 1 : F[X])} = _
  simp

/-- Stix–Vdovina: `D` "ramifies exactly in `t = 0` and `t = 1`". -/
theorem ram_iff {c : F} (hc : ¬ IsSquare c) (v : FunctionFieldKernel.Place F) :
    (D hc).Ram v ↔ v.asIdeal = Ideal.span {X} ∨ v.asIdeal = Ideal.span {X - 1} := by
  have key : (D hc).Ram v ↔ v = pl (k := RatFunc F) 0 ∨ v = pl (k := RatFunc F) 1 :=
    aniso_loc (k := RatFunc F) hc v
  rw [key, ← pl_zero (F := F), ← pl_one (F := F)]
  exact or_congr HeightOneSpectrum.ext_iff HeightOneSpectrum.ext_iff

/-- Stix–Vdovina: `D` "is unramified at `t = ∞`". -/
theorem not_ramInf {c : F} (hc : ¬ IsSquare c) : ¬ (D hc).RamInf := by
  obtain ⟨z, hz⟩ := exists_sqrt_inf (k := RatFunc F)
  have e : ¬ Aniso (toInf (RatFunc F) (pk (C c))) (toInf (RatFunc F) (pk bb)) := fun hr =>
    (aniso_iff ((_root_.map_ne_zero (toInf (RatFunc F))).2 (a_ne (k := RatFunc F) hc))
      ((_root_.map_ne_zero (toInf (RatFunc F))).2 (b_ne (k := RatFunc F)))).1 hr (splits_of_sq hz)
  exact e

/-- The place `t = 2`. -/
def pl2 : FunctionFieldKernel.Place F :=
  ⟨Ideal.span {X - C 2}, (Ideal.span_singleton_prime (X_sub_C_ne_zero 2)).2
    (irreducible_X_sub_C 2).prime, by simpa using X_sub_C_ne_zero (2 : F)⟩

/-- `D` with the places `{∞, t = 2}` lies in the scope of the theorem. -/
theorem inScope {c : F} (hc : ¬ IsSquare c) : (D hc).InScope {pl2} := by
  refine ⟨not_ramInf hc, Finset.singleton_nonempty _, fun v hv => ?_⟩
  rw [Finset.mem_singleton.1 hv, ram_iff]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (GoodF.odd (F := F))
  rintro (h | h)
  · have : (X : F[X]) ∈ Ideal.span {(X - C 2 : F[X])} := by
      change _ ∈ (pl2 : FunctionFieldKernel.Place F).asIdeal
      rw [h]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at this
    exact h2 (by simpa using this)
  · have : (X - 1 : F[X]) ∈ Ideal.span {(X - C 2 : F[X])} := by
      change _ ∈ (pl2 : FunctionFieldKernel.Place F).asIdeal
      rw [h]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at this
    norm_num at this

end
end Sanity.Example

end
