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
public import DegreeSixKernel.LatticeDecay.Ei.Cen
public import DegreeSixKernel.LatticeDecay.Ei.Wang
public import DegreeSixKernel.KernelCore.Approx
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The approximation system of SL₁(A), weak approximation and a seed. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField
open scoped Quaternion

noncomputable section
variable {Z : Setup} {I : Invol Z} {v : Place}

/-- The projection `x ↦ (x + s x s / r) / 2` onto the centralizer. -/
def projC (I : Invol Z) : Z.D →ₗ[ℚ] Z.D := (2 * (I.r : ℚ))⁻¹ • fPlus I

theorem projC_of_comm {x : Z.D} (h : Commute x I.s) : projC I x = x := by
  rw [projC, LinearMap.smul_apply, fPlus_of_comm I h,
    inv_smul_smul₀ (mul_ne_zero two_ne_zero (r_ne I))]

theorem comm_projC (I : Invol Z) (x : Z.D) : Commute (projC I x) I.s :=
  (comm_fPlus I x).smul_left _

/-- An element of `F` of norm one whose trace is an integer is a twelfth root of unity. -/
theorem pow_twelve {K : Type} [Field K] [CharZero K] {c : K} {t : ℤ} (ht : |t| ≤ 2)
    (h : c ^ 2 = t * c - 1) : c ^ 12 = 1 := by
  rw [abs_le] at ht
  obtain ⟨h1, h2⟩ := ht
  interval_cases t <;> push_cast at h
  · obtain rfl : c = -1 := by
      have : (c + 1) ^ 2 = 0 := by linear_combination h
      linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    norm_num
  · have : c ^ 3 = 1 := by linear_combination (c - 1) * h
    rw [show 12 = 3 * 4 from rfl, pow_mul, this, one_pow]
  · have : c ^ 4 = 1 := by linear_combination (c ^ 2 - 1) * h
    rw [show 12 = 4 * 3 from rfl, pow_mul, this, one_pow]
  · have : c ^ 6 = 1 := by linear_combination (c ^ 4 + c ^ 3 - c - 1) * h
    rw [show 12 = 6 * 2 from rfl, pow_mul, this, one_pow]
  · obtain rfl : c = 1 := by
      have : (c - 1) ^ 2 = 0 := by linear_combination h
      linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    norm_num

namespace Cen

variable (E : Cen I)

/-! ### Elements of `SL₁(A)` -/

/-- The underlying element of `A`. -/
def av (g : E.SL) : E.A := E.pre (val g.1)

variable {E}

@[simp] theorem ι_av (g : E.SL) : E.ι (E.av g) = val g.1 := (E.mem_SL.1 g.2).1

@[simp] theorem N_av (g : E.SL) : E.N (E.av g) = 1 := (E.mem_SL.1 g.2).2

theorem av_ne (g : E.SL) : E.av g ≠ 0 := E.ne_of_N1 (N_av g)

@[simp] theorem av_mul (g h : E.SL) : E.av (g * h) = E.av g * E.av h :=
  E.inj (by rw [map_mul, ι_av, ι_av, ι_av]; rfl)

@[simp] theorem av_one : E.av 1 = 1 := E.inj (by rw [map_one, ι_av]; rfl)

@[simp] theorem av_inv (g : E.SL) : E.av g⁻¹ = (E.av g)⁻¹ :=
  E.inj (by rw [map_inv₀, ι_av, ι_av, Subgroup.coe_inv, val_inv])

@[simp] theorem av_pow (g : E.SL) (n : ℕ) : E.av (g ^ n) = E.av g ^ n :=
  E.inj (by rw [map_pow, ι_av, ι_av, Subgroup.coe_pow, val_pow])

theorem sl_ext {g h : E.SL} (e : E.av g = E.av h) : g = h :=
  Subtype.ext (G_ext (by rw [← ι_av, ← ι_av, e]))

variable (E)

/-- The element of `SL₁(A)` with underlying element `x`. -/
def mkS (x : E.A) (h : E.N x = 1) : E.SL := ⟨E.toG x h, E.toG_mem x h⟩

@[simp] theorem av_mkS (x : E.A) (h : E.N x = 1) : E.av (E.mkS x h) = x := E.pre_ι x

@[simp] theorem val_mkS (x : E.A) (h : E.N x = 1) : val (E.mkS x h).1 = E.ι x := rfl

/-- `g - 1`. -/
def vc (g : E.SL) : E.A := E.av g - 1

theorem ι_vc (g : E.SL) : E.ι (E.vc g) = vec g.1 := by rw [vc, vec, map_sub, map_one, ι_av]

/-- Conjugation by `c`. -/
def cjS {c : E.A} (hc : c ≠ 0) (g : E.SL) : E.SL :=
  E.mkS (c * E.av g * c⁻¹) (by
    rw [map_mul, map_mul, N_inv, N_av, mul_one, mul_inv_cancel₀ (E.N_ne hc)])

theorem vc_cjS {c : E.A} (hc : c ≠ 0) (g : E.SL) : E.vc (E.cjS hc g) = c * E.vc g * c⁻¹ := by
  rw [vc, vc, cjS, av_mkS, mul_sub, sub_mul, mul_one, mul_inv_cancel₀ hc]

theorem N_cm {a b : E.A} (ha : a ≠ 0) (hb : b ≠ 0) : E.N (a * b * a⁻¹ * b⁻¹) = 1 := by
  have := E.N_ne ha
  have := E.N_ne hb
  simp only [map_mul, N_inv]; field_simp

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def cm {a b : E.A} (ha : a ≠ 0) (hb : b ≠ 0) : E.SL := E.mkS _ (E.N_cm ha hb)

theorem coe_cm {a b : E.A} (ha : a ≠ 0) (hb : b ≠ 0) :
    (E.cm ha hb).1 = cmG (E.ι_ne ha) (E.ι_ne hb) :=
  G_ext (by simp [cm, cmG])

/-! ### The system -/

/-- `SL₁(A)` with the filtration induced at each place. -/
def sys : Sys Place E.SL fun _ ↦ E.SL where
  f _ := MonoidHom.id _
  K v n := (FG Z v n).comap E.SL.subtype
  anti _ _ _ h _ hg := FG_anti h hg
  conj v g n := (exists_conj_Ksub (Z.toLoc v g.1) n).imp fun _ h u hu ↦ by
    change Z.toLoc v (g.1⁻¹ * u.1 * g.1) ∈ Ksub Z v n
    rw [map_mul, map_mul, map_inv]; exact h _ hu
  ae x := finite_not_Ksub x.1

theorem mem_K {n : ℕ} {g : E.SL} : g ∈ E.sys.K v n ↔ GD v n (E.ι (E.vc g)) := by
  rw [ι_vc]; exact mem_FG

theorem mem_K0 {g : E.SL} : g ∈ E.sys.K v 0 ↔ At v (E.ι (E.av g)) := by
  rw [ι_av]; exact mem_Ksub0_toLoc

theorem compactK : E.sys.CompactK := by
  classical
  intro v n
  obtain ⟨T, hT⟩ := exists_index (Z := Z) (v := v) n
  let P : Z.Gv v → E.SL → Prop := fun c g ↦ c⁻¹ * Z.toLoc v g.1 ∈ Ksub Z v n
  refine ⟨T.image fun c ↦ if h : ∃ g, P c g then h.choose else 1, fun g hg ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := hT _ hg
  have hP : ∃ g, P c g := ⟨g, h⟩
  refine ⟨hP.choose, Finset.mem_image.2 ⟨c, hc, dite_eq_left hP⟩, ?_⟩
  have := mul_mem (inv_mem hP.choose_spec) h
  change Z.toLoc v (hP.choose.1⁻¹ * g.1) ∈ Ksub Z v n
  rw [map_mul, map_inv]
  simpa [mul_assoc] using this

/-! ### Weak approximation -/

/-- Simultaneous approximation in `A`. -/
theorem exists_approxA (T : Finset Place) (x : Place → E.A) (n : ℕ) :
    ∃ y : E.A, ∀ v ∈ T, GD v n (E.ι y - E.ι (x v)) := by
  choose k hk using fun v : Place ↦ exists_gd_linear (v := v) (projC I)
  obtain ⟨y, hy⟩ := exists_approx_k T (fun v ↦ Z.loc v (E.ι (x v))) (n + T.sup k)
  refine ⟨E.pre (projC I y), fun v hv ↦ ?_⟩
  rw [E.ι_pre (comm_projC I y)]
  have h1 : GD v (n + T.sup k : ℕ) (y - E.ι (x v)) := by
    rw [GD, map_sub]; exact dp_swap (hy v hv)
  have h2 := hk v _ _ h1
  rw [map_sub, projC_of_comm (E.comm _)] at h2
  have := Finset.le_sup (f := k) hv
  exact h2.mono (by omega)

/-- **Weak approximation** in `SL₁(A)`. -/
theorem weak : E.sys.Weak := by
  classical
  intro T g n
  choose c u hc hu hcu using fun v ↦ exists_comm (F := E.F) (N_av (g v))
  have hcm : ∀ v, g v = E.cm (inv_ne_zero (hc v)) (hu v) := fun v ↦
    sl_ext (by rw [cm, av_mkS, inv_inv]; exact hcu v)
  let A : ∀ v, (Z.Dv v)ˣ := fun v ↦ Units.map (Z.loc v).toMonoidHom (Units.mk0 _ (E.ι_ne (inv_ne_zero (hc v))))
  let B : ∀ v, (Z.Dv v)ˣ := fun v ↦ Units.map (Z.loc v).toMonoidHom (Units.mk0 _ (E.ι_ne (hu v)))
  choose m hm using fun v ↦ cm_cont (A v) (B v) n
  rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, by simp [Sys.Close]⟩
  obtain ⟨x, hx⟩ := E.exists_approxA T (fun v ↦ (c v)⁻¹) (T.sup m)
  obtain ⟨y, hy⟩ := E.exists_approxA T (fun v ↦ u v) (T.sup m)
  have key : ∀ v ∈ T, ∃ (hx0 : E.ι x ≠ 0) (hy0 : E.ι y ≠ 0),
      (cmL (A v) (B v))⁻¹ * Z.toLoc v (cmG hx0 hy0) ∈ Ksub Z v n := fun v hv ↦ by
    have hle : (m v : ℤ) ≤ (T.sup m : ℕ) := Int.ofNat_le.2 (Finset.le_sup (f := m) hv)
    have h1 := (hx v hv).mono hle
    have h2 := (hy v hv).mono hle
    rw [GD, map_sub] at h1 h2
    exact hm v _ _ h1 h2
  obtain ⟨hx0, hy0, -⟩ := key v₀ hv₀
  have hx0' : x ≠ 0 := fun e ↦ hx0 (by rw [e, map_zero])
  have hy0' : y ≠ 0 := fun e ↦ hy0 (by rw [e, map_zero])
  refine ⟨E.cm hx0' hy0', fun v hv ↦ ?_⟩
  obtain ⟨_, _, h⟩ := key v hv
  change Z.toLoc v ((g v).1⁻¹ * (E.cm hx0' hy0').1) ∈ Ksub Z v n
  have e : Z.toLoc v (cmG (E.ι_ne (inv_ne_zero (hc v))) (E.ι_ne (hu v))) = cmL (A v) (B v) :=
    lval_inj (by simp [lval_cmL, cmG, A, B])
  rw [map_mul, map_inv, coe_cm, hcm v, coe_cm, e]
  exact h

/-! ### An element of infinite order -/

theorem isIntegral_cjF {c : E.F} (h : IsIntegral ℤ c) : IsIntegral ℤ (E.cjF c) :=
  h.map E.cjF.toRingHom.toIntAlgHom

theorem pow_twelve_of_norm {c : E.F} (hc : IsIntegral ℤ c) (hn : Algebra.norm ℚ c = 1) :
    c ^ 12 = 1 := by
  have h1 := E.norm_eq_aux c
  rw [hn, Rat.cast_one] at h1
  obtain ⟨z, rfl⟩ := E.κ.surjective c
  have ht : IsIntegral ℤ (2 * z.re) := by
    have := hc.add (E.isIntegral_cjF hc)
    rw [cjF_κ, κ_eq, κ_eq] at this
    have e : (z.re : E.F) + z.im * E.ω + ((star z).re + (star z).im * E.ω) =
        algebraMap ℚ E.F (2 * z.re) := by simp; ring
    rw [e] at this
    exact (isIntegral_algebraMap_iff ).1 this
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 ht
  rw [norm_κ, QuadraticAlgebra.norm_def] at hn
  have ht' : (t : ℚ) = 2 * z.re := ht
  have hr := r_neg I
  have hb : |t| ≤ 2 := by
    have : (t : ℚ) ^ 2 ≤ 4 := by rw [ht']; nlinarith [mul_self_nonneg z.im]
    have : t ^ 2 ≤ 4 := by exact_mod_cast this
    rw [abs_le]; constructor <;> nlinarith
  refine pow_twelve hb ?_
  have e : E.κ z + E.cjF (E.κ z) = t := by
    rw [cjF_κ, κ_eq, κ_eq]
    have := congrArg (Rat.cast : ℚ → E.F) ht'
    push_cast at this
    rw [this]; simp; ring
  linear_combination E.κ z * e + h1

/-- An element of infinite order in `SL₁(A)` lying in the order. -/
theorem exists_inf : ∃ g : E.SL, val g.1 ∈ Z.O ∧ ∀ n : ℕ, 0 < n → g ^ n ≠ 1 :=
  E.with_sub 0 fun L _ _ _ f _ hL _ ↦ by
    have h6 := E.rank_sub hL
    obtain ⟨u, hu, hn, hinf⟩ := exists_unit_inf L (by rw [h6, Z.six]; norm_num)
    have hu0 : u ≠ 0 := by rintro rfl; simp at hn
    set c := Algebra.norm E.F u with hcdef
    have hc : IsIntegral ℤ c := Algebra.isIntegral_norm E.F hu
    have hcn : Algebra.norm ℚ c = 1 := by rw [hcdef, Algebra.norm_norm, hn]
    have hc12 := E.pow_twelve_of_norm hc hcn
    have hc0 : c ≠ 0 := by rintro h; rw [h] at hc12; simp at hc12
    have hci : IsIntegral ℤ c⁻¹ := by
      have : c⁻¹ = c ^ 11 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc12])
      rw [this]; exact hc.pow _
    let z : L := u ^ 3 * algebraMap E.F L c⁻¹
    have hz : IsIntegral ℤ z := (hu.pow 3).mul (hci.map (algebraMap E.F L).toIntAlgHom)
    have hzN : E.N (f z) = 1 := by
      rw [E.N_emb f hL, map_mul, map_pow, Algebra.norm_algebraMap, hL, ← hcdef, ← mul_pow,
        mul_inv_cancel₀ hc0, one_pow]
    have hzi : IsIntegral ℤ (E.ι (f z)) := hz.map ((E.emb f).restrictScalars ℤ)
    obtain ⟨m, hm, hmO⟩ := exists_pow_mem_O hzi (by rw [nrdQ_ι, hzN, map_one])
    refine ⟨E.mkS (f z ^ m) (by rw [map_pow, hzN, one_pow]), by rwa [val_mkS, map_pow],
      fun n hn0 e ↦ hinf (3 * (m * n) * 12) (by positivity) ?_⟩
    have e1 : z ^ (m * n) = 1 := f.toRingHom.injective (by
      change f _ = f _
      rw [map_pow, map_one, pow_mul, ← E.av_mkS (f z ^ m) (by rw [map_pow, hzN, one_pow]),
        ← av_pow, e, av_one])
    have e2 : u ^ 3 = z * algebraMap E.F L c := by
      simp only [z, map_inv₀]; rw [inv_mul_cancel_right₀ ((map_ne_zero _).2 hc0)]
    rw [mul_assoc, pow_mul, e2, mul_pow, pow_mul z, e1, one_pow, one_mul, mul_comm, pow_mul,
      ← map_pow, hc12, map_one, one_pow]

end Cen

end

end LatticeDecay.Ei
end
