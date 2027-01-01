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
public import DegreeSixKernel.LayerExclusion.Ar.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A reference generator in a prescribed norm class

`exists_hs_loc` adapts `KernelCore.MN.exists_pow_of_nr`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Ar

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob

open CubicSupply.Ar

section
variable {L : Type} [Field L] [NumberField L]

/-- The residue of `z` at `v` lies in the prime field. -/
def InP (v : Pl L) (z : 𝓞 L) : Prop := ∃ n : ℤ, red v z = n

theorem hs_sq (v : Pl L) (a t : Lˣ) : hs v a (t ^ 2) = 1 := by
  rw [pow_two, hs_mul, Int.units_mul_self]

theorem hs_zpow (v : Pl L) (a : Lˣ) {t : Lˣ} (h : hs v a t = 1) (n : ℤ) :
    hs v a (t ^ n) = 1 := by
  have : ∀ k : ℕ, hs v a (t ^ k) = 1 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, ← one_pow 2, hs_sq]
    | succ k ih => rw [pow_succ, hs_mul, ih, h, one_mul]
  cases n with
  | ofNat k => simpa using this k
  | negSucc k => rw [zpow_negSucc, hs_inv, this]

/-- Elements close to `1` at one place are local norms there. -/
theorem exists_hs_loc {m : ℕ} (hm : m ≠ 0) : ∃ k : ℕ, ∀ (a c : Lˣ) (v : Pl L), Abv m v →
    vl v ((c : L) - 1) ≤ vl v (m : L) ^ k → hs v a c = 1 := by
  obtain ⟨k, hk⟩ := exists_bound (abvSet L m) (fun v k ↦ ∀ a c : Lˣ,
      vl v ((c : L) - 1) ≤ vl v (m : L) ^ k → hs v a c = 1)
    (fun v i j hij h a c hc ↦ h a c (hc.trans (pow_vl_anti v m hij))) fun v hv ↦ by
      have hv' := (mem_abvSet hm).1 hv
      let _ : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have hn : ((2 : ℕ) : v.adicCompletion L) ≠ 0 := Nat.cast_ne_zero.2 two_ne_zero
      set e := TauCeti.natCastValuation (v.adicCompletion L) 2 hn with he
      have hle := TauCeti.unitFiltration_le_range_powMonoidHom hn (i := e + 1) fun p hp hpK hpn ↦
        TauCeti.natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self _) hp hpK hpn
      obtain ⟨k, hk⟩ := exists_pow_le hv' (b := exp (-((e + 1 + e : ℕ) : ℤ))) exp_ne_zero
      refine ⟨k + 1, fun a c hc ↦ ?_⟩
      have h1 : Valued.v (lc v c : v.adicCompletion L) = 1 := by
        rw [valued_lc]; exact vl_eq_one_of_lt (hc.trans_lt (pow_lt_one' hv' (Nat.succ_ne_zero k)))
      have h2 : Valued.v ((lc v c : v.adicCompletion L) - 1) ≤ exp (-((e + 1 + e : ℕ) : ℤ)) := by
        rw [valued_lc_sub_one]; exact (hc.trans (pow_vl_anti v m (Nat.le_succ k))).trans hk
      obtain ⟨t, ht⟩ := hle ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v
        (u := lc v c)).2 ⟨h1, h2⟩)
      have ht' : v.unitAtFinitePlace c = t ^ 2 := ht.symm
      unfold hs; rw [ht']
      exact TauCeti.hilbertSymbol_eq_one_of_isSquare_right _ ⟨t, pow_two t⟩
  exact ⟨k, fun a c v hv ↦ hk v ((mem_abvSet hm).2 hv) a c⟩

/-- A unit in the norm class of `β`. -/
theorem exists_unit_cls (v : Pl L) (a β : Lˣ)
    (h : hs v a β = 1 ∨ ∃ π : Lˣ, vl v (π : L) = exp (-1) ∧ hs v a π = 1) :
    ∃ γ : Lˣ, vl v (γ : L) = 1 ∧ hs v a γ = hs v a β := by
  rcases h with h | ⟨π, hπ, h⟩
  · exact ⟨1, by simp, by rw [h, ← one_pow 2, hs_sq]⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, vl v (β : L) = exp n := by
    have := vl_ne_zero v β.ne_zero
    exact ⟨_, (exp_log this).symm⟩
  refine ⟨β * π ^ n, ?_, by rw [hs_mul, hs_zpow v a h, mul_one]⟩
  have e : ∀ n : ℤ, exp (-1 : ℤ) ^ n = exp (-n) := fun n ↦ by
    cases n with
    | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, ← exp_nsmul]; simp
    | negSucc k => rw [zpow_negSucc, ← exp_nsmul, ← exp_neg]; simp
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hn, hπ, e, ← exp_add]
  simp

theorem ne_zero_of_vl {v : Pl L} {x : L} (h : vl v x = 1) : x ≠ 0 := by
  rintro rfl; simp at h

theorem coe_ne_zero_of_vl {v : Pl L} {x : 𝓞 L} (h : vl v (x : L) = 1) : (x : L) ≠ 0 :=
  ne_zero_of_vl h

end

namespace CF
variable {g : Cub} {L : Type} [Field L] [NumberField L] {u : 𝓞 L} (F : CF g L u)
include F

theorem vl_u {w : Pl L} (hw : Irr (prm w) g) : vl w (u : L) = 1 := red_unit fun h ↦ by
  have := (F.indep hw (i := 0) (j := 1) (k := 0) (by rw [red_z3]; simpa [el] using h)).2.1
  exact (prm_prime w).not_dvd_one (Int.natCast_dvd_natCast.1 this)

theorem not_inP_sq {w : Pl L} (hw : Irr (prm w) g) : ¬ InP w (u ^ 2) := by
  rintro ⟨n, hn⟩
  have := (F.indep hw (i := -n) (j := 0) (k := 1) (by
    rw [map_pow] at hn; rw [red_z3]; simp [el, hn])).2.2
  exact (prm_prime w).not_dvd_one (Int.natCast_dvd_natCast.1 this)

/-- A local choice of generator. -/
theorem exists_loc {w : Pl L} (hw : Irr (prm w) g) (a β : Lˣ)
    (h : hs w a β = 1 ∨ ∃ π : Lˣ, vl w (π : L) = exp (-1) ∧ hs w a π = 1) :
    ∃ (z : 𝓞 L) (γ : Lˣ), vl w (γ : L) = 1 ∧ vl w ((z : L) - γ) < 1 ∧ ¬ InP w z ∧
      hs w a γ = hs w a β := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_unit_cls w a β h
  obtain ⟨z, hz⟩ := w.exists_valuation_sub_lt_of_integer (K := L) hγ.le 1
  change vl w ((z : L) - γ) < 1 at hz
  have hz1 : vl w (z : L) = 1 := (Valuation.map_eq_of_sub_lt _ (hγ ▸ hz)).trans hγ
  by_cases hP : InP w z
  · have hu := F.vl_u hw
    let t : Lˣ := Units.mk0 _ (coe_ne_zero_of_vl hu)
    refine ⟨z * u ^ 2, γ * t ^ 2, ?_, ?_, ?_, by rw [hs_mul, hs_sq, mul_one, hγ']⟩
    · simp [t, hγ, hu]
    · have e : ((z * u ^ 2 : 𝓞 L) : L) - ((γ * t ^ 2 : Lˣ) : L) = ((z : L) - γ) * (u : L) ^ 2 := by
        simp [t]; ring
      rwa [e, map_mul, map_pow, hu, one_pow, mul_one]
    · rintro ⟨n, hn⟩
      obtain ⟨i, hi⟩ := hP
      have hi0 : ¬ (prm w : ℤ) ∣ i := fun h ↦ red_ne hz1 (hi.trans (red_z.2 h))
      obtain ⟨j, hj⟩ := exists_inv hi0
      have hj' : (j : RF w) * i - 1 = 0 := by simpa using red_z.2 hj
      refine F.not_inP_sq hw ⟨j * n, ?_⟩
      rw [map_mul, hi] at hn
      push_cast
      linear_combination (j : RF w) * hn - red w (u ^ 2) * hj'
  · exact ⟨z, γ, hγ, hz, hP, hγ'⟩

end CF

section
variable {L : Type} [Field L] [NumberField L]

/-- In a cubic extension, a root of a reducible cubic lies in the base field. -/
theorem mem_of_root {F E : Type} [Field F] [Field E] [Algebra F E] [Finite E]
    (h3 : Module.finrank F E = 3) {a b c x : F} {t : E}
    (ht : CubicSupply.Ar.cub (algebraMap F E a) (algebraMap F E b) (algebraMap F E c) t = 0)
    (hx : CubicSupply.Ar.cub a b c x = 0) : ∃ y : F, algebraMap F E y = t := by
  have hi : IsIntegral F t := .of_finite F t
  have hroot : Polynomial.aeval t (cubicP a b c) = 0 := by rw [aeval_cubicP]; exact ht
  have hd := minpoly.degree_dvd hi
  rw [h3] at hd
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
  · exact minpoly.natDegree_eq_one_iff.1 h
  · have he : cubicP a b c = minpoly F t := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hi) (cubicP_monic a b c) (minpoly.dvd F t hroot)
      (by rw [h, cubicP_natDegree])
    have hr : (minpoly F t).IsRoot x := by
      rw [← he]; simpa [cubicP, CubicSupply.Ar.cub] using hx
    have h1 : (minpoly F t).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hi) hr)
    omega

theorem finrank_RF {g : Cub} {u : 𝓞 L} (F : CF g L u) {w : Pl L} (hw : Irr (prm w) g) :
    Module.finrank (ZMod (prm w)) (RF w) = 3 := by
  let φ := algebraMap (ZMod (prm w)) (RF w)
  let f : ZMod (prm w) × ZMod (prm w) × ZMod (prm w) → RF w :=
    fun x ↦ el (red w u) (φ x.1) (φ x.2.1) (φ x.2.2)
  have ht : CubicSupply.Ar.cub (φ ((-g.a : ℤ) : ZMod (prm w))) (φ g.b) (φ ((-g.c : ℤ) : ZMod (prm w)))
      (red w u) = 0 := red_cub w F.rt
  have hb : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := el_eq_zero φ hw.ne' ht (i := x.1 - y.1) (j := x.2.1 - y.2.1)
        (k := x.2.2 - y.2.2) (by
          simp only [f, el, map_sub] at hxy ⊢; linear_combination hxy)
      exact Prod.ext (sub_eq_zero.1 h1) (Prod.ext (sub_eq_zero.1 h2) (sub_eq_zero.1 h3))
    · obtain ⟨i, j, k, rfl⟩ := F.span hw y
      exact ⟨(i, j, k), by simp only [f, φ, red_z3, alg_z]⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hb)
  rw [card_RF_finrank, Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hc
  exact Nat.pow_right_injective (prm_prime w).two_le (hc.symm.trans (by ring))

/-- If the residue of `z` lies outside `𝔽_p`, its cubic is irreducible modulo `p`. -/
theorem irr_of_not_inP {w : Pl L} (h3 : Module.finrank (ZMod (prm w)) (RF w) = 3) {g : Cub}
    {z : 𝓞 L} (hz : CubicSupply.Ar.cub ((-g.a : ℤ) : 𝓞 L) g.b ((-g.c : ℤ) : 𝓞 L) z = 0)
    (hP : ¬ InP w z) : Irr (prm w) g := by
  refine irr_iff fun x hx ↦ hP ?_
  rw [ev_eqA] at hx
  obtain ⟨y, hy⟩ := mem_of_root (E := RF w) h3 (red_cub w hz) hx
  exact ⟨y.val, by rw [← hy, ← alg_z]; congr 1; simp⟩

theorem not_inP_mul {w : Pl L} {z : 𝓞 L} {n : ℤ} (hn : ¬ (prm w : ℤ) ∣ n) (hP : ¬ InP w z) :
    ¬ InP w (n * z) := by
  rintro ⟨i, hi⟩
  obtain ⟨j, hj⟩ := exists_inv hn
  have hj' : (j : RF w) * n - 1 = 0 := by simpa using red_z.2 hj
  rw [map_mul, map_intCast] at hi
  exact hP ⟨j * i, by push_cast; linear_combination (j : RF w) * hi - red w z * hj'⟩

/-! ### Approximate norm preimages -/

/-- Stability of an approximate norm preimage under perturbation. -/
theorem exists_stableA {E : Type} [Field E] (ν : Valuation E ℤᵐ⁰) {r c x y : E} {ε : ℤᵐ⁰}
    (hr : ν r ≤ 1) (hc : ν c ≠ 0) (hε : ε ≠ 0) :
    ∃ γ : ℤᵐ⁰, γ ≠ 0 ∧ ∀ x' y' : E, ν (x' - x) ≤ γ → ν (y' - y) ≤ γ →
      ν ((x' ^ 2 - r * y' ^ 2) * c - (x ^ 2 - r * y ^ 2) * c) ≤ ε := by
  set W := max 1 (max (ν x) (ν y)) with hW
  have hW0 : W ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have hD : ν c * W ≠ 0 := mul_ne_zero hc hW0
  refine ⟨min W (ε / (ν c * W)), fun h ↦ ?_, fun x' y' hx hy ↦ ?_⟩
  · rcases min_choice W (ε / (ν c * W)) with e | e <;> rw [e] at h
    · exact hW0 h
    · exact div_ne_zero hε hD h
  have key : ∀ z z' : E, ν z ≤ W → ν (z' - z) ≤ min W (ε / (ν c * W)) →
      ν ((z' ^ 2 - z ^ 2) * c) ≤ ε := fun z z' hz h ↦ by
    have h1 : ν (z' + z) ≤ W := by
      rw [show z' + z = (z' - z) + (z + z) by ring]
      exact ν.map_add_le (h.trans (min_le_left _ _)) (ν.map_add_le hz hz)
    rw [show (z' ^ 2 - z ^ 2) * c = (z' - z) * (c * (z' + z)) by ring, map_mul, map_mul]
    calc _ ≤ ε / (ν c * W) * (ν c * W) :=
          mul_le_mul' (h.trans (min_le_right _ _)) (mul_le_mul' le_rfl h1)
      _ = ε := div_mul_cancel₀ _ hD
  rw [show (x' ^ 2 - r * y' ^ 2) * c - (x ^ 2 - r * y ^ 2) * c =
    (x' ^ 2 - x ^ 2) * c - r * ((y' ^ 2 - y ^ 2) * c) by ring]
  refine ν.map_sub_le (key x x' ((le_max_left _ _).trans (le_max_right _ _)) hx) ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' hr).trans
    (key y y' ((le_max_right _ _).trans (le_max_right _ _)) hy)

theorem exists_nearA (v : Pl L) (x : v.adicCompletion L) {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    ∃ y : L, Valued.v (algebraMap L (v.adicCompletion L) y - x) ≤ γ := by
  obtain ⟨_, hy, y, rfl⟩ := (HeightOneSpectrum.denseRange_algebraMap L v).inter_open_nonempty _
    ((v.isOpen_setOf_valued_le (K := L) hγ).preimage
      (f := fun z ↦ z - x) (continuous_id.sub continuous_const)) ⟨x, by simp⟩
  exact ⟨y, hy⟩

/-- A global approximate preimage of a local norm. -/
theorem exists_preA {v : Pl L} {r : ℤ} {c : L} (hc : c ≠ 0) (h : LocN v (r : L) c⁻¹) {ε : ℤᵐ⁰}
    (hε : ε ≠ 0) : ∃ x y : L, vl v ((x ^ 2 - r * y ^ 2) * c - 1) ≤ ε := by
  obtain ⟨X, Y, hXY⟩ := h
  let ι := algebraMap L (v.adicCompletion L)
  have hc' : ι c ≠ 0 := (_root_.map_ne_zero ι).2 hc
  obtain ⟨γ, hγ, H⟩ := exists_stableA (Valued.v : Valuation (v.adicCompletion L) ℤᵐ⁰)
    (r := ι r) (x := X) (y := Y) (by rw [valued_alg]; exact vl_intCast_le v r)
    ((Valuation.ne_zero_iff _).2 hc') hε
  obtain ⟨x, hx⟩ := exists_nearA v X hγ
  obtain ⟨y, hy⟩ := exists_nearA v Y hγ
  refine ⟨x, y, ?_⟩
  have := H _ _ hx hy
  rw [← hXY, map_inv₀, inv_mul_cancel₀ hc'] at this
  rw [← valued_alg]
  simpa only [ι, map_sub, map_mul, map_pow, map_one] using this

/-- Gluing local approximate preimages. -/
theorem exists_pre_all {m : ℕ} (hm : m ≠ 0) {r : ℤ} {c : L} (hc : c ≠ 0) (k : ℕ)
    (h : ∀ v : Pl L, Abv m v → ∃ x y : L, vl v ((x ^ 2 - r * y ^ 2) * c - 1) ≤ vl v (m : L) ^ k) :
    ∃ x y : L, Nr m k ((x ^ 2 - r * y ^ 2) * c) := by
  have hloc : ∀ v : Pl L, ∃ (x y : L) (γ : ℤᵐ⁰), γ ≠ 0 ∧ (Abv m v → ∀ x' y' : L,
      vl v (x' - x) ≤ γ → vl v (y' - y) ≤ γ →
      vl v ((x' ^ 2 - r * y' ^ 2) * c - 1) ≤ vl v (m : L) ^ k) := fun v ↦ by
    by_cases hv : Abv m v
    · obtain ⟨x, y, hxy⟩ := h v hv
      obtain ⟨γ, hγ, H⟩ := exists_stableA (vl v) (x := x) (y := y) (vl_intCast_le v r)
        (vl_ne_zero v hc) (pow_vl_ne_zero hm v k)
      refine ⟨x, y, γ, hγ, fun _ x' y' hx hy ↦ ?_⟩
      have := Valuation.map_add_le _ (H x' y' hx hy) hxy
      rwa [sub_add_sub_cancel] at this
    · exact ⟨0, 0, 1, one_ne_zero, fun h ↦ absurd h hv⟩
  choose x y γ hγ H using hloc
  obtain ⟨x', -, hx⟩ := exists_approx (abvSet L m) x γ fun v _ ↦ hγ v
  obtain ⟨y', -, hy⟩ := exists_approx (abvSet L m) y γ fun v _ ↦ hγ v
  exact ⟨x', y', fun v hv ↦ H v hv x' y' (hx v ((mem_abvSet hm).2 hv)).le
    (hy v ((mem_abvSet hm).2 hv)).le⟩

end

theorem exists_gen' (S : Md) (r : ℤ) (hr : r ≠ 0) (_ : r < 0)
    (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L) (hg : Inert S.m g)
    (hu : IsField L g u) (β : Lˣ) (hβ : ∀ v : Pl L, Abv S.m v → hs v (rU L r hr) β = 1 ∨
      ∃ π : Lˣ, vl v (π : L) = WithZero.exp (-1) ∧ hs v (rU L r hr) π = 1) :
    ∃ (u₀ : 𝓞 L) (f₀ : Cub) (t : Lˣ), IsField L f₀ u₀ ∧ Inert S.m f₀ ∧ (t : L) = u₀ ∧
      ∀ k : ℕ, ∃ x y : L, Nr S.m k ((x ^ 2 - r * y ^ 2) * β / u₀) := by
  have F := cf_of (noRoot_of S hg) hu
  have hirr : ∀ v : Pl L, Abv S.m v → Irr (prm v) g := fun v hv ↦
    irr_of hg (prm_prime v) (abvW.1 hv)
  have hloc : ∀ v : Pl L, ∃ (z : 𝓞 L) (γ : Lˣ), Abv S.m v → vl v (γ : L) = 1 ∧
      vl v ((z : L) - γ) < 1 ∧ ¬ InP v z ∧ hs v (rU L r hr) γ = hs v (rU L r hr) β :=
    fun v ↦ by
    by_cases hv : Abv S.m v
    · obtain ⟨z, γ, h⟩ := F.exists_loc (hirr v hv) _ β (hβ v hv)
      exact ⟨z, γ, fun _ ↦ h⟩
    · exact ⟨0, 1, fun h ↦ absurd h hv⟩
  choose z γ hz using hloc
  obtain ⟨d, hd⟩ := exists_hs_loc (L := L) S.hm
  obtain ⟨y, hy0, hy⟩ := exists_approx (abvSet L S.m) (fun v ↦ (γ v : L))
    (fun v ↦ vl v (S.m : L) ^ (d + 1)) fun v _ ↦ pow_vl_ne_zero S.hm v _
  have hy' : ∀ v : Pl L, Abv S.m v → vl v (y - γ v) < vl v (S.m : L) ^ (d + 1) := fun v hv ↦
    hy v ((mem_abvSet S.hm).2 hv)
  have hy2 : ∀ v : Pl L, Abv S.m v → vl v (y - γ v) < 1 := fun v hv ↦
    (hy' v hv).trans_le (pow_vl_le_one v _ _)
  have hy1 : ∀ v : Pl L, Abv S.m v → vl v y = 1 := fun v hv ↦
    (Valuation.map_eq_of_sub_lt _ ((hz v hv).1 ▸ hy2 v hv)).trans (hz v hv).1
  obtain ⟨s, hs0, hsc, w, hw⟩ := exists_clear' (m := S.m) (y := y) fun v hv ↦ by
    rw [hy1 v hv, pow_zero]
  have hs0' : (s : L) ≠ 0 := Nat.cast_ne_zero.2 hs0
  let yU : Lˣ := Units.mk0 y hy0
  let t : Lˣ := Units.mk0 (s : L) hs0' ^ 2 * yU
  have ht : (t : L) = (s : L) ^ 2 * y := rfl
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : 𝓞 L, (u₀ : L) = t := ⟨s * w, by
    rw [ht, show (((s : 𝓞 L) * w : 𝓞 L) : L) = s * w by simp, hw]; ring⟩
  have hP : ∀ v : Pl L, Abv S.m v → ¬ InP v u₀ := fun v hv ↦ by
    have hsv : vl v ((s : L) ^ 2) = 1 := by rw [map_pow, vl_coprime hsc hv, one_pow]
    have hnd : ¬ (prm v : ℤ) ∣ ((s ^ 2 : ℕ) : ℤ) := fun h ↦
      (vlz_lt.2 h).ne (by simpa using hsv)
    have e : red v u₀ = red v ((((s ^ 2 : ℕ) : ℤ) : 𝓞 L) * z v) := by
      rw [red_eq, hu₀, ht, show (((((s ^ 2 : ℕ) : ℤ) : 𝓞 L) * z v : 𝓞 L) : L) =
        (s : L) ^ 2 * z v by simp, ← mul_sub, map_mul, hsv, one_mul]
      have := Valuation.map_sub_lt _ (hy2 v hv) (hz v hv).2.1
      rwa [sub_sub_sub_cancel_right] at this
    rintro ⟨n, hn⟩
    exact not_inP_mul hnd (hz v hv).2.2.1 ⟨n, e ▸ hn⟩
  obtain ⟨v₀, hv₀⟩ := S.ex (K := L)
  obtain ⟨a, b, c, -, hrt⟩ := CubicSupply.Ar.exists_gen F.deg u₀ fun n hn ↦
    hP v₀ hv₀ ⟨n, by rw [hn, map_intCast]⟩
  have hrt' : CubicSupply.Ar.cub ((-(⟨-a, b, -c⟩ : Cub).a : ℤ) : 𝓞 L) (⟨-a, b, -c⟩ : Cub).b
      ((-(⟨-a, b, -c⟩ : Cub).c : ℤ) : 𝓞 L) u₀ = 0 := by simpa using hrt
  have hlocN : ∀ v : Pl L, Abv S.m v → LocN v (r : L) ((β : L) / u₀)⁻¹ := fun v hv ↦ by
    have h5 : hs v (rU L r hr) (yU / γ v) = 1 :=
      hd _ _ v hv (by
        rw [Units.val_div_eq_div_val]
        change vl v (y / γ v - 1) ≤ _
        rw [div_sub_one (γ v).ne_zero, map_div₀, (hz v hv).1, div_one]
        exact (hy' v hv).le.trans (pow_vl_anti v _ (Nat.le_succ d)))
    have h6 : hs v (rU L r hr) (t / β) = 1 := by
      rw [show t / β = Units.mk0 (s : L) hs0' ^ 2 * (yU / γ v) * (γ v / β) by
        rw [mul_assoc, mul_div_assoc, div_mul_div_cancel]]
      rw [hs_mul, hs_mul, hs_sq, h5, hs_div, (hz v hv).2.2.2, Int.units_mul_self]; simp
    have := (hs_eq_one v _ _).1 h6
    rwa [hu₀, inv_div, ← Units.val_div_eq_div_val]
  refine ⟨u₀, ⟨-a, b, -c⟩, t, ⟨F.deg, (aeval_poly _ _).trans hrt'⟩, fun p hp hpd ↦ ?_,
    hu₀.symm, fun k ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_above L (Ord.placeOf p hp)
    have hpv : prm v = p := by
      rw [prm, (HeightOneSpectrum.under_eq_iff_liesOver (v := Ord.placeOf p hp)).2 hv,
        Ord.prime_placeOf]
    subst hpv
    have hv' : Abv S.m v := abvW.2 hpd
    exact irr_of_not_inP (finrank_RF F (hirr v hv')) hrt' (hP v hv')
  · obtain ⟨x, y', h⟩ := exists_pre_all S.hm (r := r) (c := (β : L) / u₀)
      (div_ne_zero β.ne_zero (hu₀ ▸ t.ne_zero)) k fun v hv ↦
        exists_preA (div_ne_zero β.ne_zero (hu₀ ▸ t.ne_zero)) (hlocN v hv)
          (pow_vl_ne_zero S.hm v k)
    exact ⟨x, y', by rwa [mul_div_assoc]⟩

end

end LayerExclusion.Ar
end
