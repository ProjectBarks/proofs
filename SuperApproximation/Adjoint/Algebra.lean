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

public import SuperApproximation.Affine.NonConcentration
public import SuperApproximation.Adjoint.Base

/-!
# The rational algebra of the adjoint model
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV LieModel killing adWords)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- Elements of a span are finite combinations. -/
theorem exists_comb {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {S : Set V} {x : V}
    (hx : x ∈ Submodule.span K S) :
    ∃ (n : ℕ) (c : Fin n → K) (v : Fin n → V), (∀ k, v k ∈ S) ∧ ∑ k, c k • v k = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, fun _ => 1, fun _ => x, fun _ => hx, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, c, v, hv, rfl⟩ := hx
    obtain ⟨m, c', v', hv', rfl⟩ := hy
    exact ⟨n + m, Fin.append c c', Fin.append v v',
      Fin.addCases (fun k => by simpa using hv k) (fun k => by simpa using hv' k),
      by simp [Fin.sum_univ_add]⟩
  | smul r x _ hx =>
    obtain ⟨n, c, v, hv, rfl⟩ := hx
    exact ⟨n, fun k => r * c k, v, hv, by simp [smul_sum, mul_smul]⟩

theorem mat_ext {R : Type*} [CommRing R] {D : ℕ} {A B : Matrix (Fin D) (Fin D) R}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := ext_iff_mulVec.2 h

variable (𝔤 : LieModel)

/-! ### The bracket -/

theorem ad_skew (x y : QVec 𝔤.D) : 𝔤.ad x *ᵥ y = -(𝔤.ad y *ᵥ x) := by
  have := 𝔤.alt (x + y)
  simp only [map_add, add_mulVec, mulVec_add, 𝔤.alt, add_zero, zero_add] at this
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact this)

theorem ad_inj : Function.Injective 𝔤.ad := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine eq_zero_of_mulVec_eq_zero 𝔤.kill ?_
  ext i
  have : (killing 𝔤.ad *ᵥ x) i = (𝔤.ad (Pi.single i 1) * 𝔤.ad x).trace := by
    conv_rhs => rw [vec_eq_sum x]
    simp [killing, mulVec, dotProduct, map_sum, mul_sum, trace_sum, mul_comm]
  simp [this, hx]

/-- A retraction onto `𝔤`. -/
def un : QMat 𝔤.D →ₗ[ℚ] QVec 𝔤.D :=
  (𝔤.ad.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (ad_inj 𝔤))).choose

@[simp] theorem un_ad (x : QVec 𝔤.D) : un 𝔤 (𝔤.ad x) = x :=
  LinearMap.congr_fun
    (𝔤.ad.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (ad_inj 𝔤))).choose_spec x

/-- The action of `y` on `ad 𝔤`. -/
def ap (y : QMat 𝔤.D) : QMat 𝔤.D →ₗ[ℚ] QMat 𝔤.D := 𝔤.ad ∘ₗ y.mulVecLin ∘ₗ un 𝔤

@[simp] theorem ap_ad (y : QMat 𝔤.D) (x : QVec 𝔤.D) : ap 𝔤 y (𝔤.ad x) = 𝔤.ad (y *ᵥ x) := by
  simp [ap]

/-! ### The centroid -/

/-- The idempotent of the `i`-th factor. -/
abbrev idem (i : Fin 𝔤.r) : QMat 𝔤.D := 𝔤.sc i 1

variable {𝔤} {i j : Fin 𝔤.r}

theorem idem_mul_sc (a : 𝔤.K i) : idem 𝔤 i * 𝔤.sc i a = 𝔤.sc i a := by rw [← 𝔤.sc_mul, one_mul]
theorem sc_mul_idem (a : 𝔤.K i) : 𝔤.sc i a * idem 𝔤 i = 𝔤.sc i a := by rw [← 𝔤.sc_mul, mul_one]
theorem sc_comm (a b : 𝔤.K i) : 𝔤.sc i a * 𝔤.sc i b = 𝔤.sc i b * 𝔤.sc i a := by
  rw [← 𝔤.sc_mul, mul_comm, 𝔤.sc_mul]
theorem sc_mul_sc (h : i ≠ j) (a : 𝔤.K i) (b : 𝔤.K j) : 𝔤.sc i a * 𝔤.sc j b = 0 := by
  rw [← sc_mul_idem a, ← idem_mul_sc b, mul_assoc, ← mul_assoc (idem 𝔤 i), 𝔤.sc_orth i j h]; simp

theorem sc_mem_E (a : 𝔤.K i) : 𝔤.sc i a ∈ 𝔤.E := fun j b => by
  by_cases h : i = j
  · subst h; exact sc_comm a b
  · rw [sc_mul_sc h, sc_mul_sc (Ne.symm h)]

theorem sc_inj : Function.Injective (𝔤.sc i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra h
  exact 𝔤.sc_ne i (by rw [← mul_inv_cancel₀ h, 𝔤.sc_mul, ha, zero_mul])

theorem ad_mul_sc (a : 𝔤.K i) (x : QVec 𝔤.D) : 𝔤.ad x * 𝔤.sc i a = 𝔤.sc i a * 𝔤.ad x :=
  mat_ext fun y => by
    rw [← mulVec_mulVec, ad_skew, ← mulVec_mulVec, ad_skew 𝔤 x y, mulVec_neg, mulVec_mulVec,
      𝔤.sc_ad]

theorem ad_mem_E (x : QVec 𝔤.D) : 𝔤.ad x ∈ 𝔤.E := fun i a => ad_mul_sc a x

theorem idem_int (i : Fin 𝔤.r) : IntM (idem 𝔤 i) := by simpa using 𝔤.sc_int i 1

/-! ### Spanning by brackets -/

variable (𝔤) in
theorem exists_decomp : ∃ (R J : ℕ) (z : Fin J → QVec 𝔤.D) (f : Fin J → Fin R → QVec 𝔤.D),
    ∑ k, 𝔤.ad (z k) * (List.ofFn fun l => 𝔤.ad (f k l)).prod = 1 := by
  obtain ⟨R, hR, h⟩ := 𝔤.gen_ad
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  obtain ⟨J, c, v, hv, hs⟩ := exists_comb (h 1 𝔤.one_mem_E)
  choose x hx using hv
  refine ⟨R, J, fun k => c k • x k 0, fun k l => x k l.succ, ?_⟩
  rw [← hs]
  refine sum_congr rfl fun k _ => ?_
  rw [hx, List.ofFn_succ, List.prod_cons, map_smul, smul_mul_assoc]

/-! ### Frames -/

/-- Coordinates of the `i`-th factor over its centroid. -/
structure Frame (i : Fin 𝔤.r) where
  n : ℕ
  n_pos : 0 < n
  b : Fin n → QVec 𝔤.D
  /-- The coordinates, in `K i`. -/
  co : Fin n → QVec 𝔤.D →ₗ[ℚ] 𝔤.K i
  co_b : ∀ a c, co a (b c) = if a = c then 1 else 0
  co_sc : ∀ a s x, co a (𝔤.sc i s *ᵥ x) = s * co a x
  recon : ∀ x, ∑ a, 𝔤.sc i (co a x) *ᵥ b a = idem 𝔤 i *ᵥ x
  b_mem : ∀ a, idem 𝔤 i *ᵥ b a = b a

/-- The `i`-th factor as a vector space over its centroid. -/
def Fac (i : Fin 𝔤.r) : Type := LinearMap.range (idem 𝔤 i).mulVecLin

namespace Fac
instance : AddCommGroup (Fac i) := inferInstanceAs (AddCommGroup (LinearMap.range _))
instance : Module ℚ (Fac i) := inferInstanceAs (Module ℚ (LinearMap.range _))

def val (x : Fac i) : QVec 𝔤.D := x.1

theorem ext {x y : Fac i} (h : val x = val y) : x = y := Subtype.ext h
@[simp] theorem val_add (x y : Fac i) : val (x + y) = val x + val y := rfl
@[simp] theorem val_zero : val (0 : Fac i) = 0 := rfl
@[simp] theorem val_qsmul (r : ℚ) (x : Fac i) : val (r • x) = r • val x := rfl

theorem fix (x : Fac i) : idem 𝔤 i *ᵥ val x = val x := by
  obtain ⟨_, y, rfl⟩ := x
  change idem 𝔤 i *ᵥ (idem 𝔤 i *ᵥ y) = idem 𝔤 i *ᵥ y
  rw [mulVec_mulVec, idem_mul_sc]

def proj (i : Fin 𝔤.r) : QVec 𝔤.D →ₗ[ℚ] Fac i := (idem 𝔤 i).mulVecLin.rangeRestrict
@[simp] theorem val_proj (x : QVec 𝔤.D) : val (proj i x) = idem 𝔤 i *ᵥ x := rfl

instance : SMul (𝔤.K i) (Fac i) := ⟨fun s x => proj i (𝔤.sc i s *ᵥ val x)⟩
@[simp] theorem val_smul (s : 𝔤.K i) (x : Fac i) : val (s • x) = 𝔤.sc i s *ᵥ val x := by
  change idem 𝔤 i *ᵥ (𝔤.sc i s *ᵥ val x) = _
  rw [mulVec_mulVec, idem_mul_sc]

instance : Module (𝔤.K i) (Fac i) where
  one_smul x := ext (by rw [val_smul, fix])
  mul_smul s t x := ext (by simp [𝔤.sc_mul])
  smul_zero s := ext (by simp)
  smul_add s x y := ext (by simp [mulVec_add])
  add_smul s t x := ext (by simp [add_mulVec])
  zero_smul x := ext (by simp)

instance : IsScalarTower ℚ (𝔤.K i) (Fac i) := ⟨fun r s x => ext (by simp)⟩
instance : Module.Finite ℚ (Fac i) := inferInstanceAs (Module.Finite ℚ (LinearMap.range _))
instance : Module.Finite (𝔤.K i) (Fac i) := Module.Finite.of_restrictScalars_finite ℚ _ _

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → Fac i) : val (∑ k ∈ s, f k) = ∑ k ∈ s, val (f k) :=
  map_sum (⟨⟨val, rfl⟩, fun _ _ => rfl⟩ : Fac i →+ QVec 𝔤.D) f s

end Fac

theorem nonempty_frame (i : Fin 𝔤.r) : Nonempty (Frame i) := by
  let B := Module.finBasis (𝔤.K i) (Fac i)
  refine ⟨⟨_, ?_, fun a => (B a).val, fun a => (B.coord a).restrictScalars ℚ ∘ₗ Fac.proj i,
    fun a c => ?_, fun a s x => ?_, fun x => ?_, fun a => (B a).fix⟩⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h
    have : Subsingleton (Fac i) := Module.finrank_zero_iff.1 h
    refine 𝔤.sc_ne i (mat_ext fun v => ?_)
    rw [zero_mulVec]
    exact congrArg Fac.val (Subsingleton.elim (Fac.proj i v) 0)
  · have : Fac.proj i (B c).val = B c := Fac.ext (B c).fix
    simp [this, Finsupp.single_apply, eq_comm]
  · have : Fac.proj i (𝔤.sc i s *ᵥ x) = s • Fac.proj i x := Fac.ext (by
      rw [Fac.val_smul, Fac.val_proj, Fac.val_proj, mulVec_mulVec, mulVec_mulVec, idem_mul_sc,
        sc_mul_idem])
    simp [this]
  · have := congrArg Fac.val (B.sum_repr (Fac.proj i x))
    rw [Fac.val_sum] at this
    simpa using this

/-- A chosen frame. -/
def frame (i : Fin 𝔤.r) : Frame i := (nonempty_frame i).some

namespace Frame
variable (F : Frame i)

/-- The coordinates as central matrices. -/
def cf (a : Fin F.n) : QVec 𝔤.D →ₗ[ℚ] QMat 𝔤.D := 𝔤.sc i ∘ₗ F.co a

theorem cf_apply (a : Fin F.n) (x : QVec 𝔤.D) : F.cf a x = 𝔤.sc i (F.co a x) := rfl

/-- The matrix unit sending `b c` to `b a`. -/
def u (a c : Fin F.n) : QMat 𝔤.D :=
  LinearMap.toMatrix' ((LinearMap.applyₗ (F.b a) ∘ₗ mulVecBilin ℚ ℚ) ∘ₗ F.cf c)

theorem u_mulVec (a c : Fin F.n) (x : QVec 𝔤.D) : F.u a c *ᵥ x = F.cf c x *ᵥ F.b a := by
  simp [u]

theorem cf_b (a c : Fin F.n) : F.cf a (F.b c) = if a = c then idem 𝔤 i else 0 := by
  rw [cf_apply, F.co_b]; split_ifs <;> simp

theorem cf_sc (a : Fin F.n) (s : 𝔤.K i) (x : QVec 𝔤.D) :
    F.cf a (𝔤.sc i s *ᵥ x) = 𝔤.sc i s * F.cf a x := by rw [cf_apply, cf_apply, F.co_sc, 𝔤.sc_mul]

theorem cf_cf (a c : Fin F.n) (x y : QVec 𝔤.D) : F.cf a (F.cf c x *ᵥ y) = F.cf c x * F.cf a y :=
  F.cf_sc a _ y
theorem cf_idem' (a : Fin F.n) (x : QVec 𝔤.D) : F.cf a x * idem 𝔤 i = F.cf a x := sc_mul_idem _
theorem cf_comm (a c : Fin F.n) (x y : QVec 𝔤.D) : F.cf a x * F.cf c y = F.cf c y * F.cf a x :=
  sc_comm _ _

theorem cf_idem (a : Fin F.n) (x : QVec 𝔤.D) : F.cf a (idem 𝔤 i *ᵥ x) = F.cf a x := by
  rw [cf_apply, cf_apply, F.co_sc, one_mul]

theorem idem_cf (a : Fin F.n) (x : QVec 𝔤.D) : idem 𝔤 i * F.cf a x = F.cf a x := idem_mul_sc _

theorem recon' (x : QVec 𝔤.D) : ∑ a, F.cf a x *ᵥ F.b a = idem 𝔤 i *ᵥ x := F.recon x

theorem u_mul_u (a c a' c' : Fin F.n) : F.u a c * F.u a' c' = if c = a' then F.u a c' else 0 :=
  mat_ext fun x => by
    rw [← mulVec_mulVec, u_mulVec, u_mulVec, cf_cf, cf_b]
    split_ifs
    · rw [u_mulVec, cf_idem']
    · simp

theorem sum_u : ∑ a, F.u a a = idem 𝔤 i := mat_ext fun x => by
  rw [sum_mulVec, ← F.recon']; simp [u_mulVec]

theorem u_mem (a c : Fin F.n) : F.u a c ∈ 𝔤.E := fun j s => mat_ext fun x => by
  simp only [← mulVec_mulVec, u_mulVec]
  rw [mulVec_mulVec]
  by_cases h : i = j
  · subst h; rw [F.cf_sc, cf_apply, sc_comm]
  · rw [← F.cf_idem c (𝔤.sc j s *ᵥ x), mulVec_mulVec, sc_mul_sc h,
      show 𝔤.sc j s * F.cf c x = 0 from sc_mul_sc (Ne.symm h) _ _]; simp

theorem sc_mul_u (s : 𝔤.K i) (a c : Fin F.n) : F.u a c * 𝔤.sc i s = 𝔤.sc i s * F.u a c :=
  F.u_mem a c i s

/-- Expansion of an element of `E` in matrix units. -/
theorem expand {y : QMat 𝔤.D} (hy : y ∈ 𝔤.E) :
    idem 𝔤 i * y = ∑ a, ∑ c, F.cf a (y *ᵥ F.b c) * F.u a c := mat_ext fun x => by
  rw [← hy, ← mulVec_mulVec, ← F.recon']
  simp only [sum_mulVec, mulVec_sum, ← mulVec_mulVec, u_mulVec]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have e : y * 𝔤.sc i (F.co c x) = F.cf c x * y := hy i _
  rw [mulVec_mulVec, show y * F.cf c x = _ from e, ← mulVec_mulVec, ← F.cf_idem' c x, ← mulVec_mulVec (y *ᵥ F.b c),
    ← F.recon', mulVec_sum]
  exact sum_congr rfl fun a _ => by rw [F.cf_idem', mulVec_mulVec, mulVec_mulVec, cf_comm]

end Frame

end

end Calculus.Ad
