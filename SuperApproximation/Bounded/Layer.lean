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

public import SuperApproximation.Affine.Kernels
public import SuperApproximation.Bounded.Places
public import SuperApproximation.Bounded.LieCert

/-!
# Layers of the congruence filtration

`Lv M p j g x` says that `Ad g ≡ 1 + p^j ad x` modulo `p^(j+1)`. At good primes this
identifies `ker (p^j) / ker (p^(j+1))` with `(ℤ/p)^D`, compatibly with conjugation and
commutators.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Vectors and the bracket over any ring -/

abbrev ZVec (D : ℕ) : Type := Fin D → ℤ
abbrev SVec (q₀ D : ℕ) : Type := Fin D → sint q₀
abbrev RVec (p D : ℕ) : Type := Fin D → ZMod p

/-- Casting an integer vector. -/
def cv {R : Type*} [Ring R] {D : ℕ} (z : ZVec D) : Fin D → R := fun i => z i

section Cast
variable {R S : Type*} [Ring R] [Ring S] {D : ℕ}

@[simp] theorem cv_apply (z : ZVec D) (i : Fin D) : (cv z : Fin D → R) i = z i := rfl
@[simp] theorem cv_add (z w : ZVec D) : (cv (z + w) : Fin D → R) = cv z + cv w := by ext; simp
@[simp] theorem cv_sub (z w : ZVec D) : (cv (z - w) : Fin D → R) = cv z - cv w := by ext; simp
@[simp] theorem cv_neg (z : ZVec D) : (cv (-z) : Fin D → R) = -cv z := by ext; simp
@[simp] theorem cv_zero : (cv 0 : Fin D → R) = 0 := by ext; simp
theorem cv_sum {ι : Type*} (s : Finset ι) (z : ι → ZVec D) :
    (cv (∑ k ∈ s, z k) : Fin D → R) = ∑ k ∈ s, cv (z k) := by ext; simp

theorem map_cv (f : R →+* S) (z : ZVec D) : f ∘ cv z = cv z := by ext; simp

end Cast

theorem exists_cv {p D : ℕ} (x : RVec p D) : ∃ z : ZVec D, cv z = x := by
  choose z hz using fun i => ZMod.intCast_surjective (x i)
  exact ⟨z, funext hz⟩

/-- An integer lift. -/
def zlift {p D : ℕ} (x : RVec p D) : ZVec D := (exists_cv x).choose

@[simp] theorem cv_zlift {p D : ℕ} (x : RVec p D) : cv (zlift x) = x := (exists_cv x).choose_spec

theorem cv_eq_iff {p D : ℕ} (z w : ZVec D) :
    (cv z : RVec p D) = cv w ↔ LdV p p ((cv z : QVec D) - cv w) := by
  refine Iff.trans ⟨congrFun, funext⟩ (forall_congr' fun i => ?_)
  rw [cv_apply, cv_apply, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, Pi.sub_apply, cv_apply,
    cv_apply, ← Int.cast_sub]
  exact ⟨fun ⟨k, hk⟩ => ⟨1, Nat.coprime_one_left _, k, by rw [hk]; simp⟩, Ld.dvd_of_int⟩

section Bracket
variable (𝔤 : LieModel)

/-- The adjoint operators of the basis over `ℤ`. -/
def adZ (i : Fin 𝔤.D) : ZMat 𝔤.D := (exists_zq (𝔤.ad_int _ (intV_eb i))).choose

theorem zq_adZ (i : Fin 𝔤.D) : zq _ (adZ 𝔤 i) = 𝔤.ad (eb i) :=
  (exists_zq (𝔤.ad_int _ (intV_eb i))).choose_spec

/-- `ad` over any commutative ring. -/
def adG {R : Type*} [CommRing R] : (Fin 𝔤.D → R) →ₗ[R] Matrix (Fin 𝔤.D) (Fin 𝔤.D) R :=
  Fintype.linearCombination R fun i => (Int.castRingHom R).mapMatrix (adZ 𝔤 i)

theorem adG_apply {R : Type*} [CommRing R] (x : Fin 𝔤.D → R) :
    adG 𝔤 x = ∑ i, x i • (Int.castRingHom R).mapMatrix (adZ 𝔤 i) := rfl

theorem adG_rat (x : QVec 𝔤.D) : adG 𝔤 x = 𝔤.ad x := by
  rw [adG_apply, ad_eq_sum 𝔤 x]
  exact sum_congr rfl fun i _ => by rw [← zq_adZ]

theorem map_adG {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin 𝔤.D → R) :
    f.mapMatrix (adG 𝔤 x) = adG 𝔤 (f ∘ x) := by
  rw [adG_apply, adG_apply, map_sum]
  refine sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp

end Bracket

section SV
variable {q₀ D r : ℕ}

/-- Forgetting integrality. -/
abbrev sqv (x : SVec q₀ D) : QVec D := (sint q₀).subtype ∘ x

/-- Reduction. -/
abbrev rv (r : ℕ) (x : SVec q₀ D) : RVec r D := fun i => ratMod r (x i)

theorem sqv_inj : Function.Injective (sqv (q₀ := q₀) (D := D)) := fun x y h =>
  funext fun i => Subtype.ext (congrFun h i)

theorem sqv_cv (z : ZVec D) : sqv (cv z : SVec q₀ D) = cv z := map_cv _ z
theorem rv_cv (z : ZVec D) : rv r (cv z : SVec q₀ D) = cv z := by ext; simp [rv, ratMod]

theorem rv_eq (hr : r.Coprime q₀) (x : SVec q₀ D) : rv r x = sintMod hr ∘ x := rfl

theorem rv_add (hr : r.Coprime q₀) (x y : SVec q₀ D) : rv r (x + y) = rv r x + rv r y := by
  simp only [rv_eq hr]; ext; simp
theorem rv_sub (hr : r.Coprime q₀) (x y : SVec q₀ D) : rv r (x - y) = rv r x - rv r y := by
  simp only [rv_eq hr]; ext; simp
theorem rv_neg (hr : r.Coprime q₀) (x : SVec q₀ D) : rv r (-x) = -rv r x := by
  simp only [rv_eq hr]; ext; simp
theorem rv_zero (hr : r.Coprime q₀) : rv r (0 : SVec q₀ D) = 0 := by
  simp only [rv_eq hr]; ext; simp

theorem rv_mulVec (hr : r.Coprime q₀) (A : SMat q₀ D) (x : SVec q₀ D) :
    rv r (A *ᵥ x) = smod hr A *ᵥ rv r x := funext fun i => RingHom.map_mulVec (sintMod hr) A x i

theorem sqv_mulVec (A : SMat q₀ D) (x : SVec q₀ D) : sqv (A *ᵥ x) = sqm q₀ D A *ᵥ sqv x :=
  funext fun i => RingHom.map_mulVec _ _ _ _

theorem sqv_sub (x y : SVec q₀ D) : sqv (x - y) = sqv x - sqv y := rfl

theorem rv_eq_iff (hr : r ∈ moduli q₀) (x y : SVec q₀ D) :
    rv r x = rv r y ↔ LdV r r (sqv x - sqv y) := by
  refine Iff.trans ⟨congrFun, funext⟩ (forall_congr' fun i => ?_)
  change sintMod hr.2 (x i) = sintMod hr.2 (y i) ↔ Ld r r ((x i - y i : sint q₀) : ℚ)
  rw [ld_iff_dv hr, dv_sint_iff hr, map_sub, sub_eq_zero]

theorem sqm_adG (𝔤 : LieModel) (x : SVec q₀ 𝔤.D) : sqm q₀ _ (adG 𝔤 x) = 𝔤.ad (sqv x) := by
  rw [map_adG, adG_rat]

end SV


/-! ### Ring identities -/

section Ident
variable {R : Type*} [Ring R] {m r : ℕ}

theorem dv_mul_layer (hr : r ∣ m) {X Y a b : R} (hX : Dv (m * r) (X - m • a))
    (hY : Dv (m * r) (Y - m • b)) : Dv (m * r) (X + Y + X * Y - m • (a + b)) := by
  have h1 : Dv m X := by simpa using (hX.of_dvd (dvd_mul_right m r)).add (Dv.smul m a)
  have h2 : Dv r Y := by
    simpa using (hY.of_dvd (dvd_mul_left r m)).add ((Dv.smul m b).of_dvd hr)
  have := ((hX.add hY).add (h1.mul h2))
  convert this using 1
  rw [smul_add]; abel

theorem dv_comm_layer (hr : r ∣ m) {k : ℕ} {X Y U a b : R} (hX : Dv (m * r) (X - m • a))
    (hY : Dv (k * r) (Y - k • b)) (hU : Dv r (U - 1)) :
    Dv (m * k * r) ((X * Y - Y * X) * U - (m * k) • (a * b - b * a)) := by
  have h1 : Dv m X := by simpa using (hX.of_dvd (dvd_mul_right m r)).add (Dv.smul m a)
  have h2 : Dv k Y := by simpa using (hY.of_dvd (dvd_mul_right k r)).add (Dv.smul k b)
  have e1 : m * r * k = m * k * r := by ring
  have e2 : m * (k * r) = m * k * r := by ring
  have e3 : k * r * m = m * k * r := by ring
  have e4 : k * (m * r) = m * k * r := by ring
  have d1 : Dv (m * k * r) (X * Y - (m • a) * (k • b)) := by
    have := (e1 ▸ hX.mul h2).add (e2 ▸ (Dv.smul m a).mul hY)
    convert this using 1; noncomm_ring
  have d2 : Dv (m * k * r) (Y * X - (k • b) * (m • a)) := by
    have := (e3 ▸ hY.mul h1).add (e4 ▸ (Dv.smul k b).mul hX)
    convert this using 1; noncomm_ring
  have d3 : Dv (m * k * r) ((X * Y - Y * X) * (U - 1)) :=
    ((h1.mul h2).sub (mul_comm k m ▸ h2.mul h1)).mul hU
  have e5 : (m • a) * (k • b) - (k • b) * (m • a) = (m * k) • (a * b - b * a) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm k m]
  rw [← e5]
  convert (d1.sub d2).add d3 using 1
  noncomm_ring

end Ident

/-! ### The layers -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- `Ad g ≡ 1 + m ad x` modulo `m r`. -/
def LayS (m r : ℕ) (g : gen Ω) (x : SVec q₀ M.𝔤.D) : Prop :=
  Dv (m * r) (sA M g - 1 - m • adG M.𝔤 x)

theorem sA_mul_adG (h : gen Ω) (x : SVec q₀ M.𝔤.D) :
    sA M h * adG M.𝔤 x = adG M.𝔤 (sA M h *ᵥ x) * sA M h := by
  apply sqm_inj
  rw [map_mul, map_mul, sqm_adG, sqm_adG, sqv_mulVec]
  exact (M.aut h).2 _

theorem adG_mulVec (x y : SVec q₀ M.𝔤.D) :
    adG M.𝔤 (adG M.𝔤 x *ᵥ y) = adG M.𝔤 x * adG M.𝔤 y - adG M.𝔤 y * adG M.𝔤 x := by
  apply sqm_inj
  rw [map_sub, map_mul, map_mul, sqm_adG, sqm_adG, sqm_adG, sqv_mulVec, sqm_adG]
  exact M.𝔤.jacobi _ _

variable {M}
namespace LayS
variable {m r k : ℕ} {g g' : gen Ω} {x y : SVec q₀ M.𝔤.D}

theorem one : LayS M m r 1 0 := by simp [LayS, Dv.zero]

theorem dv (h : LayS M m r g x) : Dv m (sA M g - 1) := by
  simpa using (Dv.of_dvd (dvd_mul_right m r) h).add (Dv.smul m (adG M.𝔤 x))

theorem mul (hr : r ∣ m) (h : LayS M m r g x) (h' : LayS M m r g' y) :
    LayS M m r (g * g') (x + y) := by
  have := dv_mul_layer hr h h'
  unfold LayS
  rw [map_mul, map_add]
  convert this using 2
  noncomm_ring

theorem dv_inv (h : LayS M m r g x) : Dv m (sA M g⁻¹ - 1) := by
  have : sA M g⁻¹ - 1 = -(sA M g⁻¹ * (sA M g - 1)) := by
    rw [mul_sub, sA_inv_mul, mul_one, neg_sub]
  rw [this]; exact (h.dv.mul_left _).neg

theorem inv (hr : r ∣ m) (h : LayS M m r g x) : LayS M m r g⁻¹ (-x) := by
  have h1 : Dv r (sA M g⁻¹ - 1) := h.dv_inv.of_dvd hr
  have := (Dv.neg h).sub (h.dv.mul h1)
  unfold LayS
  rw [map_neg, smul_neg]
  convert this using 1
  rw [mul_sub, sub_mul, sub_mul, sA_mul_inv]; noncomm_ring

theorem conj (h : LayS M m r g x) (u : gen Ω) :
    LayS M m r (u * g * u⁻¹) (sA M u *ᵥ x) := by
  have := (Dv.mul_left (sA M u) h).mul_right (sA M u⁻¹)
  unfold LayS
  convert this using 1
  rw [mul_sub, mul_sub, sub_mul, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, sA_mul_adG,
    mul_assoc _ (sA M u), sA_mul_inv, mul_one, map_mul, map_mul]

theorem comm (hr : r ∣ m) (hk : r ∣ k) (h : LayS M m r g x) (h' : LayS M k r g' y) :
    LayS M (m * k) r ⁅g, g'⁆ (adG M.𝔤 x *ᵥ y) := by
  have hU : Dv r (sA M g⁻¹ * sA M g'⁻¹ - 1) := by
    have := ((h.dv_inv.of_dvd hr).mul_right (sA M g'⁻¹)).add (h'.dv_inv.of_dvd hk)
    rwa [sub_mul, one_mul, sub_add_sub_cancel] at this
  unfold LayS
  rw [sA_comm_sub, adG_mulVec]
  exact dv_comm_layer hr h h' hU

end LayS
end Model

/-! ### The reduced layers -/

section Red
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- `Ad g ≡ 1 + p^j ad x` modulo `p^(j+1)`. -/
def Lv (p j : ℕ) (g : gen Ω) (x : RVec p M.𝔤.D) : Prop :=
  ∃ y : SVec q₀ M.𝔤.D, rv p y = x ∧ LayS M (p ^ j) p g y

/-- The action of `g` on `(ℤ/p)^D`. -/
def ract (p : ℕ) (g : gen Ω) (x : RVec p M.𝔤.D) : RVec p M.𝔤.D := red p (M.ρ g) *ᵥ x

/-- The bracket on `(ℤ/p)^D`. -/
def brk {p : ℕ} (x y : RVec p M.𝔤.D) : RVec p M.𝔤.D := adG M.𝔤 x *ᵥ y

/-- The vector of `g` in the `j`-th layer. -/
def lvec (p j : ℕ) (g : gen Ω) : RVec p M.𝔤.D := Classical.epsilon (Lv M p j g)

/-- A prime at which the layers of the model are copies of the Lie algebra. -/
structure Good (p : ℕ) : Prop where
  prime : p.Prime
  ndvd : ¬ p ∣ q₀
  inj : ∀ x : QVec M.𝔤.D, LdM p p (M.𝔤.ad x) → LdV p p x
  inner : ∀ Y : QMat M.𝔤.D, LdM p 1 Y → (∀ i, LdM p p (ddef M.𝔤 Y (eb i))) →
    ∃ z : ZVec M.𝔤.D, LdM p p (Y - M.𝔤.ad (cv z))
  full : ∀ j : ℕ, 1 ≤ j → ∀ x : RVec p M.𝔤.D, ∃ g, Lv M p j g x
  nosplit : ∀ H : Subgroup (gen Ω), KCovers (M.ker p) H → KCovers (M.ker (p ^ 2)) H

theorem cv_eb {D : ℕ} (i : Fin D) : (cv (Pi.single i 1) : QVec D) = eb i := by
  ext k; simp [Pi.single_apply, apply_ite]

/-- The quotient `(Ad g - 1) / m` is an approximate derivation. -/
theorem ddef_of_eq {m : ℕ} (hm : 0 < m) {g : gen Ω} {Y : SMat q₀ M.𝔤.D}
    (hY : sA M g - 1 = m • Y) (i : Fin M.𝔤.D) :
    Dv m (adG M.𝔤 (Y *ᵥ cv (Pi.single i 1)) -
      (Y * adG M.𝔤 (cv (Pi.single i 1)) - adG M.𝔤 (cv (Pi.single i 1)) * Y)) := by
  set e : SVec q₀ M.𝔤.D := cv (Pi.single i 1)
  have h := sA_mul_adG M g e
  rw [sub_eq_iff_eq_add.1 hY, add_mulVec, one_mulVec, smul_mulVec, map_add, map_nsmul] at h
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add] at h
  refine dv_of_nsmul_smat hm ⟨-(adG M.𝔤 (Y *ᵥ e) * Y), ?_⟩
  rw [mul_smul, smul_neg, smul_neg, smul_sub, smul_sub]
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_eq_zero, ← h]
  abel

theorem layS_of_red {p j : ℕ} (hp : p ∈ moduli q₀) {g : gen Ω} {z : ZVec M.𝔤.D}
    (h : red (p ^ (j + 1)) (M.ρ g) =
      redM (p ^ (j + 1)) (1 + ((p : ℚ) ^ j) • M.𝔤.ad (cv z))) :
    LayS M (p ^ j) p g (cv z) := by
  have hm : p ^ (j + 1) ∈ moduli q₀ := ⟨pow_pos hp.1 _, hp.2.pow_left _⟩
  have e : (1 + ((p : ℚ) ^ j) • M.𝔤.ad (cv z)) =
      sqm q₀ _ (1 + (p ^ j) • adG M.𝔤 (cv z : SVec q₀ M.𝔤.D)) := by
    rw [map_add, map_one, map_nsmul, sqm_adG, sqv_cv, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]
  rw [e, redM_sqm hm.2, red_eq_mred M hm.2, mred_apply, smod_eq_iff hm, pow_succ] at h
  unfold LayS
  rwa [sub_sub]

theorem exists_goodPrime (hL : LayersC) : ∃ p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → Good M p := by
  obtain ⟨N, hN, hI⟩ := exists_inner M.𝔤
  obtain ⟨p₀, hL⟩ := hL q₀ d Ω M
  refine ⟨max N p₀, fun p hp hq hlt => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt
  obtain ⟨hinj, hin⟩ := hI p hp.pos (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hN h1))
  obtain ⟨hfull, hns⟩ := hL p hp hq h2
  refine ⟨hp, hq, hinj, hin, fun j hj x => ?_, hns⟩
  obtain ⟨g, -, hg⟩ := hfull j hj (cv (zlift x)) fun i => den_one_intCast _
  exact ⟨g, _, (rv_cv _).trans (cv_zlift x), layS_of_red M (prime_mem_moduli hp hq) hg⟩

variable {M} {p : ℕ}

namespace Good
variable (G : Good M p)
include G

theorem mod : p ∈ moduli q₀ := prime_mem_moduli G.prime G.ndvd
theorem pmod (j : ℕ) : p ^ j ∈ moduli q₀ := pow_mem_moduli G.prime G.ndvd j
theorem neZero : NeZero p := ⟨G.prime.ne_zero⟩

theorem ract_one (x : RVec p M.𝔤.D) : ract M p 1 x = x := by
  rw [ract, red_eq_mred M G.mod.2, map_one, one_mulVec]

theorem ract_mul (g h : gen Ω) (x : RVec p M.𝔤.D) : ract M p (g * h) x = ract M p g (ract M p h x) := by
  rw [ract, ract, ract, red_eq_mred M G.mod.2, map_mul, mulVec_mulVec]; rfl

theorem ract_congr {g h : gen Ω} (e : g⁻¹ * h ∈ M.ker p) : ract M p g = ract M p h := by
  funext x
  rw [ract, ract, red_eq_mred M G.mod.2, red_eq_mred M G.mod.2, (mred_eq_iff M G.mod g h).2 e]

theorem ract_of_mem {g : gen Ω} (h : g ∈ M.ker p) (x : RVec p M.𝔤.D) : ract M p g x = x := by
  rw [ract, red_eq_mred M G.mod.2, (mem_mker M G.mod g).1 h, one_mulVec]

end Good

theorem ract_add (g : gen Ω) (x y : RVec p M.𝔤.D) : ract M p g (x + y) = ract M p g x + ract M p g y :=
  Matrix.mulVec_add _ _ _
theorem ract_sub (g : gen Ω) (x y : RVec p M.𝔤.D) : ract M p g (x - y) = ract M p g x - ract M p g y :=
  Matrix.mulVec_sub _ _ _
theorem ract_neg (g : gen Ω) (x : RVec p M.𝔤.D) : ract M p g (-x) = -ract M p g x :=
  Matrix.mulVec_neg _ _
theorem ract_zero (g : gen Ω) : ract M p g 0 = 0 := Matrix.mulVec_zero _

theorem dvd_pow_of_pos {j : ℕ} (hj : 1 ≤ j) : p ∣ p ^ j := dvd_pow_self p (by omega)

namespace Lv
variable (G : Good M p) {j k : ℕ} {g g' : gen Ω} {x y : RVec p M.𝔤.D}
include G

theorem one : Lv M p j 1 0 := ⟨0, rv_zero G.mod.2, LayS.one⟩

theorem mem (h : Lv M p j g x) : g ∈ M.ker (p ^ j) :=
  let ⟨_, _, h⟩ := h; (mem_mker_dv M (G.pmod j) g).2 h.dv

theorem mul (hj : 1 ≤ j) (h : Lv M p j g x) (h' : Lv M p j g' y) : Lv M p j (g * g') (x + y) := by
  obtain ⟨x, rfl, h⟩ := h; obtain ⟨y, rfl, h'⟩ := h'
  exact ⟨_, rv_add G.mod.2 _ _, h.mul (dvd_pow_of_pos hj) h'⟩

theorem inv (hj : 1 ≤ j) (h : Lv M p j g x) : Lv M p j g⁻¹ (-x) := by
  obtain ⟨x, rfl, h⟩ := h
  exact ⟨_, rv_neg G.mod.2 _, h.inv (dvd_pow_of_pos hj)⟩

theorem conj (h : Lv M p j g x) (u : gen Ω) : Lv M p j (u * g * u⁻¹) (ract M p u x) := by
  obtain ⟨x, rfl, h⟩ := h
  exact ⟨_, rv_mulVec G.mod.2 _ _, h.conj u⟩

/-- The commutator with an arbitrary element. -/
theorem shift (hj : 1 ≤ j) (h : Lv M p j g x) (u : gen Ω) :
    Lv M p j ⁅u, g⁆ (ract M p u x - x) := by
  rw [sub_eq_add_neg, commutatorElement_def]
  exact (h.conj G u).mul G hj (h.inv G hj)

theorem comm (hj : 1 ≤ j) (hk : 1 ≤ k) (h : Lv M p j g x) (h' : Lv M p k g' y) :
    Lv M p (j + k) ⁅g, g'⁆ (brk M x y) := by
  obtain ⟨x, rfl, h⟩ := h; obtain ⟨y, rfl, h'⟩ := h'
  refine ⟨_, ?_, pow_add p j k ▸ h.comm (dvd_pow_of_pos hj) (dvd_pow_of_pos hk) h'⟩
  rw [rv_mulVec G.mod.2, brk, map_adG]; rfl

theorem eq_zero_iff (h : Lv M p j g x) : g ∈ M.ker (p ^ (j + 1)) ↔ x = 0 := by
  obtain ⟨x, rfl, h⟩ := h
  rw [mem_mker_dv M (G.pmod _), pow_succ, ← rv_zero (D := M.𝔤.D) G.mod.2, rv_eq_iff G.mod]
  have h0 : sqv (0 : SVec q₀ M.𝔤.D) = 0 := rfl
  rw [h0, sub_zero]
  constructor
  · intro hg
    have : Dv (p ^ j * p) (p ^ j • adG M.𝔤 x) := by simpa using hg.sub h
    have := (ldM_iff_dv G.mod _).2 (dv_of_nsmul_smat (pow_pos G.prime.pos j) this)
    rw [sqm_adG] at this
    exact G.inj _ this
  · intro hx
    have : Dv p (adG M.𝔤 x) := (ldM_iff_dv G.mod _).1 (by rw [sqm_adG]; exact ldM_ad _ hx)
    simpa using Dv.add h (this.smul_smul (p ^ j))

theorem unique (hj : 1 ≤ j) (h : Lv M p j g x) (h' : Lv M p j g y) : x = y := by
  have := (h.mul G hj (h'.inv G hj)).eq_zero_iff G
  rw [mul_inv_cancel] at this
  exact add_neg_eq_zero.1 (this.1 (one_mem _))

theorem lvec_eq (hj : 1 ≤ j) (h : Lv M p j g x) : lvec M p j g = x :=
  unique G hj (Classical.epsilon_spec (p := Lv M p j g) ⟨x, h⟩) h

theorem of_mem (h : g ∈ M.ker (p ^ (j + 1))) : Lv M p j g 0 :=
  ⟨0, rv_zero G.mod.2, by simpa [LayS, pow_succ] using (mem_mker_dv M (G.pmod _) g).1 h⟩

theorem congr (hj : 1 ≤ j) (h : Lv M p j g x) (e : g⁻¹ * g' ∈ M.ker (p ^ (j + 1))) :
    Lv M p j g' x := by
  simpa using h.mul G hj (of_mem G e)

theorem mem_iff (hj : 1 ≤ j) (h : Lv M p j g x) (h' : Lv M p j g' y) :
    g⁻¹ * g' ∈ M.ker (p ^ (j + 1)) ↔ x = y := by
  rw [((h.inv G hj).mul G hj h').eq_zero_iff G, neg_add_eq_zero]

theorem list_prod (hj : 1 ≤ j) {ι : Type*} (l : List ι) (f : ι → gen Ω) (v : ι → RVec p M.𝔤.D)
    (h : ∀ i ∈ l, Lv M p j (f i) (v i)) : Lv M p j (l.map f).prod (l.map v).sum := by
  induction l with
  | nil => exact one G
  | cons i l ih =>
    exact (h i (by simp)).mul G hj (ih fun i hi => h i (by simp [hi]))

theorem ofFn_prod (hj : 1 ≤ j) {n : ℕ} {f : Fin n → gen Ω} {v : Fin n → RVec p M.𝔤.D}
    (h : ∀ i, Lv M p j (f i) (v i)) : Lv M p j (List.ofFn f).prod (∑ i, v i) := by
  have := list_prod G hj (List.finRange n) f v fun i _ => h i
  rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn] at this

end Lv

/-- Every element of `ker (p^j)` has a vector in the `j`-th layer. -/
theorem Good.exists_lv (G : Good M p) {j : ℕ} (hj : 1 ≤ j) {g : gen Ω}
    (hg : g ∈ M.ker (p ^ j)) : ∃ x, Lv M p j g x := by
  obtain ⟨Y, hY⟩ := (mem_mker_dv M (G.pmod j) g).1 hg
  obtain ⟨z, hz⟩ := G.inner (sqm q₀ _ Y) (fun a b => Ld.of_sint G.mod.2 (Y a b).2) fun i => by
    have := (ldM_iff_dv G.mod _).2 ((ddef_of_eq M (pow_pos G.prime.pos j) hY i).of_dvd
      (dvd_pow_of_pos hj))
    simp only [map_sub, map_mul, sqm_adG, sqv_mulVec, sqv_cv, cv_eb] at this
    exact this
  refine ⟨cv z, cv z, rv_cv z, ?_⟩
  rw [LayS, hY, ← smul_sub]
  refine Dv.smul_smul _ ((ldM_iff_dv G.mod _).1 ?_)
  rwa [map_sub, sqm_adG, sqv_cv]

theorem Good.lv (G : Good M p) {j : ℕ} (hj : 1 ≤ j) {g : gen Ω} (hg : g ∈ M.ker (p ^ j)) :
    Lv M p j g (lvec M p j g) := Classical.epsilon_spec (G.exists_lv hj hg)

end Red

/-! ### Fixed combinations modulo good primes -/

section Comb
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

theorem coprime_of_lt {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (h : N < p) : p.Coprime N :=
  hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hN h)

/-- Modulo good primes every vector is a sum of brackets with fixed first arguments. -/
theorem exists_brk : ∃ (n p₀ : ℕ) (a : Fin n → ZVec M.𝔤.D), ∀ p, p.Prime → p₀ < p →
    ∀ x : RVec p M.𝔤.D, ∃ y : Fin n → RVec p M.𝔤.D, ∑ k, brk M (cv (a k)) (y k) = x := by
  obtain ⟨n, N, a, hN, H⟩ := exists_brackets M.𝔤
  refine ⟨n, N, a, fun p hp hlt x => ?_⟩
  obtain ⟨y, hy⟩ := H p hp.pos (coprime_of_lt hp hN hlt) (zlift x)
  refine ⟨fun k => cv (y k), ?_⟩
  let w : ZVec M.𝔤.D := ∑ k, adG M.𝔤 (cv (a k)) *ᵥ cv (y k)
  have key : ∀ {R : Type} [CommRing R], (cv w : Fin _ → R) = ∑ k, adG M.𝔤 (cv (a k)) *ᵥ cv (y k) := by
    intro R _
    rw [cv_sum]
    refine sum_congr rfl fun k _ => ?_
    have : ∀ i, (cv (adG M.𝔤 (cv (a k)) *ᵥ cv (y k)) : Fin _ → R) i =
        (adG M.𝔤 (cv (a k)) *ᵥ cv (y k)) i := fun i => by
      have := RingHom.map_mulVec (Int.castRingHom R) (adG M.𝔤 (cv (a k))) (cv (y k)) i
      rw [show (adG M.𝔤 (cv (a k))).map (Int.castRingHom R) = adG M.𝔤 (cv (a k)) by
        rw [← RingHom.mapMatrix_apply, map_adG, map_cv], map_cv] at this
      exact this
    exact funext this
  have e : (cv (zlift x) : RVec p _) = cv w := (cv_eq_iff _ _).2 (by
    rw [key]; simp only [adG_rat]; exact hy)
  rw [cv_zlift, key] at e
  exact e.symm

/-- Modulo good primes every vector is a sum of vectors `(Ad g - 1) y` for fixed `g`. -/
theorem exists_shift : ∃ (n p₀ : ℕ) (h : Fin n → gen Ω), ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    ∀ x : RVec p M.𝔤.D, ∃ y : Fin n → RVec p M.𝔤.D, ∑ k, (ract M p (h k) (y k) - y k) = x := by
  obtain ⟨n, N, h, hN, H⟩ := exists_shifts M
  refine ⟨n, N, h, fun p hp hq hlt x => ?_⟩
  have hm := prime_mem_moduli hp hq
  obtain ⟨y, hy⟩ := H p hm (coprime_of_lt hp hN hlt) (zlift x)
  refine ⟨fun k => cv (y k), ?_⟩
  let w : SVec q₀ M.𝔤.D := ∑ k, (sA M (h k) - 1) *ᵥ cv (y k)
  have e : rv p (cv (zlift x)) = rv p w := (rv_eq_iff hm _ _).2 (by
    have : sqv w = ∑ k, (M.A (h k) - 1) *ᵥ cv (y k) := by
      ext i
      simp only [w, sqv, Function.comp_apply, Finset.sum_apply, map_sum]
      refine sum_congr rfl fun k _ => ?_
      have := congrFun (sqv_mulVec (sA M (h k) - 1) (cv (y k))) i
      rwa [map_sub, map_one, sqv_cv] at this
    rw [this, sqv_cv]; exact hy)
  rw [rv_cv, cv_zlift] at e
  rw [e]
  ext i
  change _ = sintMod hm.2 (w i)
  simp only [w, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun k _ => ?_
  have := congrFun (rv_mulVec hm.2 (sA M (h k) - 1) (cv (y k))) i
  rw [map_sub (smod hm.2), map_one, rv_cv, sub_mulVec (smod hm.2 _), one_mulVec] at this
  exact this.symm

end Comb

end

end Expansion
