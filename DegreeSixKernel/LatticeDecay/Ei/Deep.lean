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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Conj
public import DegreeSixKernel.LatticeDecay.Ei.Open
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Uniformly deep preimages under the reduced norm. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open Polynomial

variable {Z : Setup} {I : Invol Z} {v : Place} {V : Finset Place}

theorem not_dvd_of_coprime {s : ℕ} (hs : s.Coprime (modV V)) (hv : v ∈ V) : ¬ v.prime ∣ s :=
  fun hd ↦ (prime_prime v).ne_one (Nat.eq_one_of_dvd_coprimes hs hd (dvd_modV.2 hv))

theorem at_of_smul {s : ℕ} (hs0 : s ≠ 0) (hs : ¬ v.prime ∣ s) {x : Z.D}
    (h : At v ((s : ℚ) • x)) : At v x := by
  have := At.inv_smul hs h
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 hs0)] at this

theorem da_add_aux {k : ℕ} {x y : Z.D} (hx : AM.Dm V k x) (hy : AM.Dm V k y) :
    AM.Dm V k (x + y) := fun v hv ↦ (hx v hv).add (hy v hv)

/-- `x` is a unit of `O_v`. -/
def UA (v : Place) (x : Z.D) : Prop := x ≠ 0 ∧ At v x ∧ At v x⁻¹

theorem ua_one : UA v (1 : Z.D) := ⟨one_ne_zero, at_one, by rw [inv_one]; exact at_one⟩

theorem UA.mul {x y : Z.D} (hx : UA v x) (hy : UA v y) : UA v (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, hx.2.1.mul hy.2.1, by rw [mul_inv_rev]; exact hy.2.2.mul hx.2.2⟩

theorem UA.inv {x : Z.D} (hx : UA v x) : UA v x⁻¹ :=
  ⟨inv_ne_zero hx.1, hx.2.2, by rw [inv_inv]; exact hx.2.1⟩

theorem gd_sub_one_mul {k : ℤ} {x y : Z.D} (hx0 : At v x) (hx : GD v k (x - 1))
    (hy : GD v k (y - 1)) : GD v k (x * y - 1) := by
  have h1 : GD v (0 + k) (x * (y - 1)) := GD.mul (m := 0) hx0 hy
  rw [zero_add, _root_.mul_sub, mul_one] at h1
  exact h1.trans hx

theorem gd_sub_one_inv {k : ℤ} {x : Z.D} (hx : UA v x) (h : GD v k (x - 1)) :
    GD v k (x⁻¹ - 1) := by
  have h1 : GD v (0 + k) (x⁻¹ * -(x - 1)) := GD.mul (m := 0) hx.2.2 h.neg
  rwa [zero_add, neg_sub, _root_.mul_sub, mul_one, inv_mul_cancel₀ hx.1] at h1

theorem ua_of_gd {k : ℕ} {x : Z.D} (h : GD v (k + 1 : ℕ) (x - 1)) : UA v x := by
  have h1 : Dp v 1 (Z.loc v x - 1) := by
    have := h.mono (m := 1) (by omega)
    rwa [GD, map_sub, map_one] at this
  have h0 : x ≠ 0 := by
    rintro rfl
    exact not_dp_one (by simpa using h1.neg)
  refine ⟨h0, ?_, dp_inv_of_near h1 (by rw [← map_mul, mul_inv_cancel₀ h0, map_one])⟩
  simpa using At.add (h.mono (m := 0) (by omega)) at_one

theorem ua_of_nrd {x : Z.D} (h0 : x ≠ 0) (hx : At v x) (h : GQ v 0 (nrdQ x)⁻¹) : UA v x := by
  refine ⟨h0, hx, ?_⟩
  rw [inv_eq_adj h0]
  exact GD.smul (m := 0) (n := 0) h hx.adj'

namespace Cen
variable (E : Cen I)

/-- `x` is integral on `V`. -/
def LI (V : Finset Place) (x : E.A) : Prop :=
  ∃ s : ℕ, s ≠ 0 ∧ s.Coprime (modV V) ∧ IsIntegral ℤ (E.ι ((s : E.F) • x))

theorem isIntegral_ι {x : E.A} (h : IsIntegral ℤ x) : IsIntegral ℤ (E.ι x) :=
  h.map E.ι.toIntAlgHom

theorem N_conj {g : E.A} (hg : g ≠ 0) (x : E.A) : E.N (g⁻¹ * x * g) = E.N x := by
  rw [map_mul, map_mul, N_inv, mul_comm, mul_inv_cancel_left₀ (E.N_ne hg)]

theorem conj_smul (g : E.A) (c : E.F) (x : E.A) : g⁻¹ * (c • x) * g = c • (g⁻¹ * x * g) := by
  rw [mul_smul_comm, smul_mul_assoc]

theorem conj_add_one {g : E.A} (hg : g ≠ 0) (x : E.A) :
    g⁻¹ * (x + 1) * g - 1 = g⁻¹ * x * g := by
  rw [mul_add, add_mul, mul_one, inv_mul_cancel₀ hg, add_sub_cancel_right]

/-- The conjugation bound on a set of places. -/
theorem exists_conj_li : ∃ M : ℕ, M ≠ 0 ∧ ∀ (V : Finset Place) (x : E.A), E.LI V x →
    ∃ g : E.A, g ≠ 0 ∧ E.DA V 0 ((M : E.F) • (g⁻¹ * x * g)) := by
  obtain ⟨M, hM, h⟩ := E.exists_conj_bd
  refine ⟨M, hM, fun V x ⟨s, hs0, hs, hx⟩ ↦ ?_⟩
  obtain ⟨g, hg, hgM⟩ := h _ hx
  refine ⟨g, hg, fun v hv ↦ at_of_smul hs0 (not_dvd_of_coprime hs hv) ?_⟩
  rw [conj_smul, ι_nat_smul, smul_comm, ← ι_nat_smul] at hgM
  exact at_of_mem hgM

theorem li_emb {L : Type} [Field L] [NumberField L] [Algebra E.F L] (f : L →ₐ[E.F] E.A) {y : L}
    (h : Sm (modV V) 0 y) : E.LI V (f y) := by
  obtain ⟨s, hs0, hs, hy⟩ := AM.exists_coprime_int (E.emb f) h
  refine ⟨s, hs0, hs, ?_⟩
  have := E.isIntegral_ι (hy.map f.toRingHom.toIntAlgHom)
  rw [show f.toRingHom.toIntAlgHom ((s : L) * y) = f ((s : L) * y) from rfl, map_mul,
    map_natCast] at this
  rw [Algebra.smul_def, map_natCast]; exact this

/-- The bound `b` absorbs the denominator `M` on `S.V`. -/
theorem exists_absorb {M : ℕ} (hM : M ≠ 0) (S : AM.Md) : ∃ b : ℕ, ∀ (k : ℕ) (x : E.A),
    E.DA S.V 0 ((M : E.F) • x) → E.DA S.V k ((S.m : E.F) ^ (k + b) • x) := by
  obtain ⟨b, hb⟩ := E.exists_da (V := S.V) (algebraMap E.F E.A (M : E.F)⁻¹)
  refine ⟨b, fun k x hx ↦ E.da_scale ?_⟩
  have := E.da_mul (j := 0) (k := 0) hb hx
  rwa [smul_mul_smul_comm, ← Algebra.smul_def, smul_smul,
    mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 hM)] at this

/-- A conjugate of one factor of the binorm principle. -/
theorem exists_deep_of_out {M b k : ℕ} (S : AM.Md) (hs : SplOff E.F E.A S.m)
    (hM : ∀ (V : Finset Place) (x : E.A), E.LI V x →
      ∃ g : E.A, g ≠ 0 ∧ E.DA V 0 ((M : E.F) • (g⁻¹ * x * g)))
    (hb : ∀ (k : ℕ) (x : E.A), E.DA S.V 0 ((M : E.F) • x) →
      E.DA S.V k ((S.m : E.F) ^ (k + b) • x))
    {p : C3 E.F} (hp : ∀ x : E.F, cval p.a p.b p.c x ≠ 0)
    (hr : ∀ v : Pl E.F, Abv S.m v → Irreducible (p.poly.map (algebraMap E.F (v.adicCompletion E.F))))
    {q : E.F[X]} {N : E.F} (h : Out p S.m (k + b) q N) :
    ∃ x : E.A, E.N x = N ∧ E.DA S.V k (x - 1) := by
  refine with_cub hs hp hr fun L _ _ f x hL hx ↦ ?_
  obtain ⟨hN, -, hy⟩ := h L x hL hx
  have : FiniteDimensional E.F L := Module.finite_of_finrank_pos (by omega)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E.F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans E.F L
  have : NumberField L := ⟨⟩
  obtain ⟨g, hg, hgM⟩ := hM S.V _ (E.li_emb f ((sm_iff_div S.hm).1 hy))
  refine ⟨g⁻¹ * f (aeval x q) * g, by rw [E.N_conj hg, E.N_emb f hL, hN], ?_⟩
  have e : f (aeval x q) = (S.m : E.F) ^ (k + b) • f ((aeval x q - 1) / (S.m : L) ^ (k + b)) + 1 := by
    rw [Algebra.smul_def, map_pow, map_natCast, ← map_natCast f, ← map_pow, ← map_mul,
      ← eq_mul_div_pow S.hm, map_sub, map_one, sub_add_cancel]
  rw [e, E.conj_add_one hg, conj_smul]
  exact hb k _ hgM

/-- **Uniform deep preimages** under the reduced norm. -/
theorem exists_deep (S : AM.Md) (h2 : 2 ∣ S.m) (hs : SplOff E.F E.A S.m) (k : ℕ) :
    ∃ k' : ℕ, ∀ c : E.F, Nr S.m (k' + 1) c → ∃ x : E.A, E.N x = c ∧ E.DA S.V (k + 1) (x - 1) := by
  obtain ⟨M, hM0, hM⟩ := E.exists_conj_li
  obtain ⟨b, hb⟩ := E.exists_absorb hM0 S
  obtain ⟨k', hk⟩ := exists_binorm E.F S.hm (k + 1 + b)
  obtain ⟨v₀, hv₀⟩ := exists_abv (F := E.F) h2
  obtain ⟨p₁, h₁, -⟩ := exists_irr_cub (F := E.F) S.hm ∅ (by simp)
  have hp₁ := no_root (not_rootAt (h₁ v₀ hv₀))
  refine ⟨k', fun c hn ↦ ?_⟩
  have hc : c ≠ 0 := nr_ne_zero hn k'.succ_ne_zero ⟨v₀, hv₀⟩
  obtain ⟨T, hT, hT'⟩ := hk p₁ hp₁ (fun v hv ↦ not_rootAt (h₁ v hv)) c hc (hn.mono k'.le_succ)
  obtain ⟨p₂, h₂, h₂'⟩ := exists_irr_cub S.hm T hT
  have hp₂ := no_root (not_rootAt (h₂ v₀ hv₀))
  obtain ⟨q₁, q₂, N₁, N₂, rfl, o₁, o₂⟩ := hT' p₂ hp₂ h₂'
  obtain ⟨x, rfl, hx⟩ := E.exists_deep_of_out S hs hM hb hp₁ h₁ o₁
  obtain ⟨y, rfl, hy⟩ := E.exists_deep_of_out S hs hM hb hp₂ h₂ o₂
  refine ⟨x * y, map_mul _ _ _, fun v hv ↦ ?_⟩
  have hx' := hx v hv
  have hy' := hy v hv
  rw [map_sub, map_one] at hx' hy' ⊢
  rw [map_mul]
  exact gd_sub_one_mul (ua_of_gd hx').2.1 hx' hy'

end Cen

end

end LatticeDecay.Ei
end
