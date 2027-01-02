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

public import SuperApproximation.Adjoint.Comp
public import SuperApproximation.Nori.Lie

/-!
# The enveloping algebra, its center, and ideals

Over a field `K` of characteristic zero, the ideals of `𝔤 ⊗ K` are cut out by idempotents of
the center `ZK` of the enveloping algebra `EK`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open Shared (QMat QVec LieModel)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext sc_mem_E ad_mem_E)

noncomputable section

variable (𝔤 : LieModel) (K : Type) [Field K] [CharZero K]

/-- The center of the enveloping algebra. -/
def ZK : Submodule K (Mat 𝔤.D K) := spanK K (Set.range (zf 𝔤))

/-- The enveloping algebra. -/
def EK : Submodule K (Mat 𝔤.D K) := spanK K 𝔤.E

/-- The projection onto `EK`. -/
def rey : Mat 𝔤.D K →ₗ[K] Mat 𝔤.D K := ∑ k, LinearMap.mulLeftRight K (rm K (zf 𝔤 k), rm K (zd 𝔤 k))

/-- The projection onto `ZK`. -/
def avg : Mat 𝔤.D K →ₗ[K] Mat 𝔤.D K :=
  ∑ k : AI 𝔤, LinearMap.mulLeftRight K (rm K (aa k), rm K (ab k))

variable {𝔤 K}

theorem rey_apply (P : Mat 𝔤.D K) : rey 𝔤 K P = ∑ k, rm K (zf 𝔤 k) * P * rm K (zd 𝔤 k) := by
  simp [rey, LinearMap.sum_apply]
theorem avg_apply (P : Mat 𝔤.D K) : avg 𝔤 K P = ∑ k : AI 𝔤, rm K (aa k) * P * rm K (ab k) := by
  simp [avg, LinearMap.sum_apply]

/-! ### The center -/

theorem zf_mem (k : ZI 𝔤) : rm K (zf 𝔤 k) ∈ ZK 𝔤 K := rm_mem_spanK ⟨k, rfl⟩

theorem sc_mem {i : Fin 𝔤.r} (a : 𝔤.K i) : rm K (𝔤.sc i a) ∈ ZK 𝔤 K := rm_mem_spanK' (sc_mem_ZQ i a)

theorem ZK_le {T : Submodule K (Mat 𝔤.D K)} (h : ∀ k, rm K (zf 𝔤 k) ∈ T) : ZK 𝔤 K ≤ T :=
  spanK_le (by rintro _ ⟨k, rfl⟩; exact h k)

theorem EK_le {T : Submodule K (Mat 𝔤.D K)} (h : ∀ y ∈ 𝔤.E, rm K y ∈ T) : EK 𝔤 K ≤ T := spanK_le h

theorem ZK_le_EK : ZK 𝔤 K ≤ EK 𝔤 K := ZK_le fun k => rm_mem_spanK (sc_mem_E _)

theorem mul_mem_EK {x y : Mat 𝔤.D K} (hx : x ∈ EK 𝔤 K) (hy : y ∈ EK 𝔤 K) : x * y ∈ EK 𝔤 K :=
  bilin_mem_span (LinearMap.mul K _) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LinearMap.mul_apply', ← map_mul]; exact rm_mem_spanK (𝔤.mul_mem_E hx hy)) hx hy

theorem one_mem_EK : (1 : Mat 𝔤.D K) ∈ EK 𝔤 K := map_one (rm K) ▸ rm_mem_spanK 𝔤.one_mem_E

theorem ad_mem_EK (x : Vec 𝔤.D K) : ad 𝔤 K x ∈ EK 𝔤 K :=
  mem_of_rv (S := (EK 𝔤 K).comap (ad 𝔤 K)) (fun x => by
    rw [Submodule.mem_comap, ad_rv]; exact rm_mem_spanK (ad_mem_E x)) x

theorem comm_EK_ZK {y z : Mat 𝔤.D K} (hy : y ∈ EK 𝔤 K) (hz : z ∈ ZK 𝔤 K) : y * z = z * y := by
  refine sub_eq_zero.1 (bilin_mem_span (Q := ⊥)
    (LinearMap.mul K _ - (LinearMap.mul K _).flip) ?_ hy hz)
  rintro _ ⟨y, hy, rfl⟩ _ ⟨_, ⟨k, rfl⟩, rfl⟩
  simp [← map_mul, hy k.1 _, zf]

theorem comm_ZK {y z : Mat 𝔤.D K} (hy : y ∈ ZK 𝔤 K) (hz : z ∈ ZK 𝔤 K) : y * z = z * y :=
  comm_EK_ZK (ZK_le_EK hy) hz

theorem mul_mem_ZK {x y : Mat 𝔤.D K} (hx : x ∈ ZK 𝔤 K) (hy : y ∈ ZK 𝔤 K) : x * y ∈ ZK 𝔤 K :=
  bilin_mem_span (LinearMap.mul K _) (by
    rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨⟨i', j'⟩, rfl⟩, rfl⟩
    rw [LinearMap.mul_apply', ← map_mul]
    by_cases h : i = i'
    · subst h
      change rm K (𝔤.sc i _ * 𝔤.sc i _) ∈ _
      rw [← 𝔤.sc_mul]; exact sc_mem _
    · change rm K (𝔤.sc i _ * 𝔤.sc i' _) ∈ _
      rw [Calculus.Ad.sc_mul_sc h, map_zero]; exact zero_mem _) hx hy

theorem one_mem_ZK : (1 : Mat 𝔤.D K) ∈ ZK 𝔤 K := by
  rw [← map_one (rm K), ← 𝔤.sc_sum, map_sum]
  exact Submodule.sum_mem _ fun i _ => sc_mem _

theorem pow_mem_ZK {x : Mat 𝔤.D K} (hx : x ∈ ZK 𝔤 K) (n : ℕ) : x ^ n ∈ ZK 𝔤 K := by
  induction n with
  | zero => exact one_mem_ZK
  | succ n ih => rw [pow_succ]; exact mul_mem_ZK ih hx

/-- `ad` is linear over the center. -/
theorem ZK_mul_ad {z : Mat 𝔤.D K} (hz : z ∈ ZK 𝔤 K) (x : Vec 𝔤.D K) :
    z * ad 𝔤 K x = ad 𝔤 K (z *ᵥ x) := by
  refine sub_eq_zero.1 (ZK_le (T := LinearMap.ker (LinearMap.mulRight K (ad 𝔤 K x) -
    ad 𝔤 K ∘ₗ LinearMap.applyₗ x ∘ₗ mulVecBilin K K)) (fun k => ?_) hz)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact extV_eq (f := LinearMap.mulLeft K (rm K (zf 𝔤 k)) ∘ₗ ad 𝔤 K)
    (g := ad 𝔤 K ∘ₗ (rm K (zf 𝔤 k)).mulVecLin) (fun x => by simp [rm_mulVec, ← map_mul, zf, 𝔤.sc_ad]) x

theorem ad_mul_ZK {z : Mat 𝔤.D K} (hz : z ∈ ZK 𝔤 K) (x : Vec 𝔤.D K) :
    ad 𝔤 K x * z = ad 𝔤 K (z *ᵥ x) := by rw [comm_EK_ZK (ad_mem_EK x) hz, ZK_mul_ad hz]

theorem ZK_mulVec_br {z : Mat 𝔤.D K} (hz : z ∈ ZK 𝔤 K) (x y : Vec 𝔤.D K) :
    z *ᵥ (ad 𝔤 K x *ᵥ y) = ad 𝔤 K x *ᵥ (z *ᵥ y) := by
  rw [mulVec_mulVec, mulVec_mulVec, comm_EK_ZK (ad_mem_EK x) hz]

theorem pr_ZK_mul {z : Mat 𝔤.D K} (hz : z ∈ ZK 𝔤 K) (Y : Mat 𝔤.D K) :
    pr 𝔤 K (z * Y) = z *ᵥ pr 𝔤 K Y := pr_eq fun w => by
  rw [← ZK_mul_ad hz, ← mul_assoc, ← mul_assoc, ad_mul_ZK hz, trace_ad_pr]

theorem pr_mul_ZK {z : Mat 𝔤.D K} (hz : z ∈ ZK 𝔤 K) (Y : Mat 𝔤.D K) :
    pr 𝔤 K (Y * z) = z *ᵥ pr 𝔤 K Y := pr_eq fun w => by
  rw [← ZK_mul_ad hz, ← mul_assoc, ad_mul_ZK hz, ← mul_assoc, trace_mul_cycle, ZK_mul_ad hz,
    trace_ad_pr]

/-! ### The projections -/

theorem rey_mem_EK (P : Mat 𝔤.D K) : rey 𝔤 K P ∈ EK 𝔤 K :=
  mem_of_rm (S := (EK 𝔤 K).comap (rey 𝔤 K)) (fun P => by
    rw [Submodule.mem_comap, rey_apply]
    have := rm_mem_spanK (K := K) (rey_mem P)
    simp only [map_sum, map_mul] at this
    exact this) P

theorem avg_mem_ZK (P : Mat 𝔤.D K) : avg 𝔤 K P ∈ ZK 𝔤 K :=
  mem_of_rm (S := (ZK 𝔤 K).comap (avg 𝔤 K)) (fun P => by
    rw [Submodule.mem_comap, avg_apply]
    have := rm_mem_spanK' (K := K) (avg_mem P)
    simp only [map_sum, map_mul] at this
    exact this) P

theorem rey_eq {y : Mat 𝔤.D K} (h : ∀ k, y * rm K (zf 𝔤 k) = rm K (zf 𝔤 k) * y) : rey 𝔤 K y = y := by
  simp only [rey_apply, ← h, mul_assoc, ← mul_sum, ← map_mul, ← map_sum, sum_zf_mul_zd, map_one,
    mul_one]

theorem mem_EK {y : Mat 𝔤.D K} : y ∈ EK 𝔤 K ↔ ∀ k, y * rm K (zf 𝔤 k) = rm K (zf 𝔤 k) * y :=
  ⟨fun h k => comm_EK_ZK h (zf_mem k), fun h => rey_eq h ▸ rey_mem_EK y⟩

theorem avg_eq_self {z : Mat 𝔤.D K} (hz : z ∈ ZK 𝔤 K) : avg 𝔤 K z = z := by
  have : ∀ k : AI 𝔤, rm K (aa k) * z = z * rm K (aa k) := fun k =>
    comm_EK_ZK (rm_mem_spanK (aa_mem k)) hz
  simp only [avg_apply, this, mul_assoc, ← mul_sum, ← map_mul, ← map_sum, sum_aa_mul_ab, map_one,
    mul_one]

theorem mem_ZK {z : Mat 𝔤.D K} (h : ∀ x, z * ad 𝔤 K x = ad 𝔤 K x * z) : z ∈ ZK 𝔤 K := by
  have hE : ∀ y ∈ 𝔤.E, z * rm K y = rm K y * z := fun y hy => by
    let S : Submodule ℚ (QMat 𝔤.D) :=
      { carrier := {y | z * rm K y = rm K y * z}
        add_mem' := fun ha hb => by
          simp only [Set.mem_ofPred_eq] at *
          rw [map_add, add_mul, mul_add, ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r x hx => by
          simp only [Set.mem_ofPred_eq] at *
          rw [rm_smul, smul_mul_assoc, mul_smul_comm, hx] }
    exact mem_of_E (S := S) (by change z * _ = _; simp) (fun x y hy => by
      change z * _ = _ at *
      rw [map_mul, ← mul_assoc, ← ad_rv, h, mul_assoc, hy, mul_assoc]) hy
  have : ∀ k : AI 𝔤, rm K (aa k) * z = z * rm K (aa k) := fun k => (hE _ (aa_mem k)).symm
  have e : avg 𝔤 K z = z := by
    simp only [avg_apply, this, mul_assoc, ← mul_sum, ← map_mul, ← map_sum, sum_aa_mul_ab,
      map_one, mul_one]
  exact e ▸ avg_mem_ZK z

/-! ### Ideals -/

/-- Subspaces stable under `ad` are stable under `EK`. -/
theorem EK_stable {I : Submodule K (Vec 𝔤.D K)} (hI : ∀ x, ∀ y ∈ I, ad 𝔤 K x *ᵥ y ∈ I)
    {a : Mat 𝔤.D K} (ha : a ∈ EK 𝔤 K) {y : Vec 𝔤.D K} (hy : y ∈ I) : a *ᵥ y ∈ I := by
  refine EK_le (T := I.comap (LinearMap.applyₗ y ∘ₗ mulVecBilin K K)) (fun a ha => ?_) ha
  let S : Submodule ℚ (QMat 𝔤.D) :=
    { carrier := {a | ∀ y ∈ I, rm K a *ᵥ y ∈ I}
      add_mem' := fun ha hb y hy => by rw [map_add, add_mulVec]; exact add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ => by simp
      smul_mem' := fun r x hx y hy => by
        rw [rm_smul, smul_mulVec]; exact I.smul_mem _ (hx y hy) }
  exact mem_of_E (S := S) (fun y hy => by simpa using hy) (fun x a ha y hy => by
    rw [map_mul, ← mulVec_mulVec, ← ad_rv]; exact hI _ _ (ha y hy)) ha y hy

/-- A central idempotent. -/
structure Idem (e : Mat 𝔤.D K) : Prop where
  mem : e ∈ ZK 𝔤 K
  idem : e * e = e

/-- Every ideal is cut out by a central idempotent. -/
theorem exists_idem {I : Submodule K (Vec 𝔤.D K)} (hI : ∀ x, ∀ y ∈ I, ad 𝔤 K x *ᵥ y ∈ I) :
    ∃ e, Idem e ∧ ∀ x, x ∈ I ↔ e *ᵥ x = x := by
  obtain ⟨f, hf⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  let P : Mat 𝔤.D K := LinearMap.toMatrix' (I.subtype ∘ₗ f)
  have hP : ∀ x, P *ᵥ x ∈ I := fun x => by simp [P]
  have hP' : ∀ x ∈ I, P *ᵥ x = x := fun x hx => by
    have := LinearMap.congr_fun hf ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [P, this]
  have h1 : ∀ x, avg 𝔤 K P *ᵥ x ∈ I := fun x => by
    rw [avg_apply, sum_mulVec]
    refine I.sum_mem fun k _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact EK_stable hI (rm_mem_spanK (aa_mem k)) (hP _)
  have h2 : ∀ x ∈ I, avg 𝔤 K P *ᵥ x = x := fun x hx => by
    have : ∀ k : AI 𝔤, (rm K (aa k) * P * rm K (ab k)) *ᵥ x = (rm K (aa k) * rm K (ab k)) *ᵥ x :=
      fun k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
          hP' _ (EK_stable hI (rm_mem_spanK (ab_mem k)) hx)]
    simp only [avg_apply, sum_mulVec, this]
    rw [← sum_mulVec]
    simp only [← map_mul, ← map_sum, sum_aa_mul_ab, map_one, one_mulVec]
  exact ⟨_, ⟨avg_mem_ZK P, mat_ext fun x => by rw [← mulVec_mulVec, h2 _ (h1 x)]⟩,
    fun x => ⟨h2 x, fun h => h ▸ h1 x⟩⟩

namespace Idem
variable {e f : Mat 𝔤.D K}

theorem one : Idem (𝔤 := 𝔤) (K := K) 1 := ⟨one_mem_ZK, mul_one _⟩
theorem zero : Idem (𝔤 := 𝔤) (K := K) 0 := ⟨zero_mem _, mul_zero _⟩
theorem mul (he : Idem e) (hf : Idem f) : Idem (e * f) :=
  ⟨mul_mem_ZK he.mem hf.mem, by
    rw [mul_assoc, ← mul_assoc f, comm_ZK hf.mem he.mem, mul_assoc, hf.idem, ← mul_assoc, he.idem]⟩
theorem compl (he : Idem e) : Idem (1 - e) :=
  ⟨sub_mem one_mem_ZK he.mem, by simp [mul_sub, sub_mul, he.idem]⟩
theorem fix (he : Idem e) (x : Vec 𝔤.D K) : e *ᵥ (e *ᵥ x) = e *ᵥ x := by
  rw [mulVec_mulVec, he.idem]
theorem mul_compl (he : Idem e) : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.idem, sub_self]
theorem compl_mul (he : Idem e) : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.idem, sub_self]

/-- The ideal cut out by `e`. -/
def sp (e : Mat 𝔤.D K) : Submodule K (Vec 𝔤.D K) := LinearMap.range e.mulVecLin

theorem mem_sp (he : Idem e) {x : Vec 𝔤.D K} : x ∈ sp e ↔ e *ᵥ x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact he.fix y, fun h => ⟨x, h⟩⟩

theorem mem_sp' (x : Vec 𝔤.D K) : e *ᵥ x ∈ sp e := ⟨x, rfl⟩

theorem sp_stable (he : Idem e) (x : Vec 𝔤.D K) {y : Vec 𝔤.D K} (hy : y ∈ sp e) :
    ad 𝔤 K x *ᵥ y ∈ sp e := by
  rw [he.mem_sp] at *; rw [ZK_mulVec_br he.mem, hy]

theorem le_of_sp (he : Idem e) (hf : Idem f) (h : sp e ≤ sp f) : f * e = e :=
  mat_ext fun x => by rw [← mulVec_mulVec]; exact hf.mem_sp.1 (h (mem_sp' x))

theorem eq_of_sp (he : Idem e) (hf : Idem f) (h : sp e = sp f) : e = f := by
  rw [← he.le_of_sp hf h.le, comm_ZK hf.mem he.mem, hf.le_of_sp he h.ge]

theorem eq_zero (he : Idem e) (h : ∀ x, e *ᵥ x = 0) : e = 0 := mat_ext fun x => by simp [h]

theorem eq_one (he : Idem e) (h : ∀ x, e *ᵥ x = x) : e = 1 := mat_ext fun x => by simp [h]

/-- The ideal generated by a set. -/
theorem exists_gen (S : Set (Vec 𝔤.D K)) : ∃ e : Mat 𝔤.D K, Idem e ∧ (∀ x ∈ S, e *ᵥ x = x) ∧
    ∀ f, Idem f → (∀ x ∈ S, f *ᵥ x = x) → f * e = e := by
  let I : Submodule K (Vec 𝔤.D K) :=
    Submodule.span K {y | ∃ a ∈ EK 𝔤 K, ∃ x ∈ S, y = a *ᵥ x}
  have hI : ∀ x, ∀ y ∈ I, ad 𝔤 K x *ᵥ y ∈ I := fun x y hy => by
    refine (Submodule.span_le.2 ?_ : I ≤ I.comap (ad 𝔤 K x).mulVecLin) hy
    rintro _ ⟨a, ha, s, hs, rfl⟩
    exact Submodule.subset_span (a := ad 𝔤 K x *ᵥ (a *ᵥ s))
      ⟨_, mul_mem_EK (ad_mem_EK x) ha, s, hs, mulVec_mulVec s _ _⟩
  obtain ⟨e, he, h⟩ := exists_idem hI
  refine ⟨e, he, fun x hx => (h x).1 (Submodule.subset_span ⟨1, one_mem_EK, x, hx, by simp⟩),
    fun f hf hS => he.le_of_sp hf fun x hx => ?_⟩
  refine (Submodule.span_le.2 ?_ : I ≤ sp f) ((h x).2 (he.mem_sp.1 hx))
  rintro _ ⟨a, ha, s, hs, rfl⟩
  exact hf.mem_sp.2 (by rw [mulVec_mulVec, ← comm_EK_ZK ha hf.mem, ← mulVec_mulVec, hS s hs])

end Idem

/-! ### Automorphisms -/

/-- Invertible automorphisms commuting with the center. -/
structure Aut (g : Mat 𝔤.D K) : Prop extends IsHom g where
  mem : g ∈ EK 𝔤 K

namespace Aut
variable {g h g' e : Mat 𝔤.D K}

theorem one : Aut (𝔤 := 𝔤) (K := K) 1 := ⟨isHom_one, one_mem_EK⟩
theorem mul (hg : Aut g) (hh : Aut h) : Aut (g * h) :=
  ⟨hg.toIsHom.mul hh.toIsHom, mul_mem_EK hg.mem hh.mem⟩
theorem pow (hg : Aut g) (n : ℕ) : Aut (g ^ n) := by
  induction n with
  | zero => exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hg
theorem comm (hg : Aut g) (he : e ∈ ZK 𝔤 K) : g * e = e * g := comm_EK_ZK hg.mem he
theorem inv (hg : Aut g) (h1 : g * g' = 1) : Aut g' := by
  have h2 : g' * g = 1 := mul_eq_one_comm.1 h1
  refine ⟨hg.toIsHom.inv h1, mem_EK.2 fun k => ?_⟩
  calc g' * rm K (zf 𝔤 k) = g' * (rm K (zf 𝔤 k) * g) * g' := by
        rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = _ := by rw [← hg.comm (zf_mem k), ← mul_assoc, h2, one_mul]
theorem exists_inv (hg : Aut g) : ∃ g', g * g' = 1 ∧ g' * g = 1 ∧ Aut g' := by
  obtain ⟨u, rfl⟩ := hg.unit
  exact ⟨u.inv, u.val_inv, u.inv_val, hg.inv u.val_inv⟩
theorem fix (hg : Aut g) (he : Idem e) {x : Vec 𝔤.D K} (hx : e *ᵥ x = x) : e *ᵥ (g *ᵥ x) = g *ᵥ x := by
  rw [mulVec_mulVec, ← hg.comm he.mem, ← mulVec_mulVec, hx]

/-- Gluing `g` on `e` with `h` on `1 - e`. -/
def glue (e g h : Mat 𝔤.D K) : Mat 𝔤.D K := e * g + (1 - e) * h

theorem ext_cut {a b : Mat 𝔤.D K} (h1 : e * a = e * b) (h2 : (1 - e) * a = (1 - e) * b) : a = b := by
  have := congrArg₂ (· + ·) h1 h2
  simpa [← add_mul] using this

theorem glue_l (he : Idem e) : e * glue e g h = e * g := by
  rw [glue, mul_add, ← mul_assoc, ← mul_assoc, he.idem, he.mul_compl, zero_mul, add_zero]
theorem glue_r (he : Idem e) : (1 - e) * glue e g h = (1 - e) * h := by
  rw [glue, mul_add, ← mul_assoc, ← mul_assoc, he.compl.idem, he.compl_mul, zero_mul, zero_add]

theorem cut_congr {a b : Mat 𝔤.D K} (he : Idem e) (hg : g ∈ EK 𝔤 K) (h : e * a = e * b) :
    e * (g * a) = e * (g * b) := by
  rw [← mul_assoc, ← mul_assoc, ← comm_EK_ZK hg he.mem, mul_assoc, mul_assoc, h]

theorem glue_mul {g' h' : Mat 𝔤.D K} (he : Idem e) (hg : g ∈ EK 𝔤 K) (hh : h ∈ EK 𝔤 K) :
    glue e g h * glue e g' h' = glue e (g * g') (h * h') := ext_cut (e := e)
  (by rw [glue_l he, ← mul_assoc, glue_l he, mul_assoc, cut_congr he hg (glue_l he)])
  (by rw [glue_r he, ← mul_assoc, glue_r he, mul_assoc, cut_congr he.compl hh (glue_r he)])

theorem glue_self (g : Mat 𝔤.D K) : glue e g g = g := by rw [glue, ← add_mul]; simp

theorem glue_mem (he : Idem e) (hg : g ∈ EK 𝔤 K) (hh : h ∈ EK 𝔤 K) : glue e g h ∈ EK 𝔤 K :=
  add_mem (mul_mem_EK (ZK_le_EK he.mem) hg) (mul_mem_EK (ZK_le_EK he.compl.mem) hh)

theorem glue_ad (he : Idem e) (x : Vec 𝔤.D K) :
    ad 𝔤 K (glue e g h *ᵥ x) = glue e (ad 𝔤 K (g *ᵥ x)) (ad 𝔤 K (h *ᵥ x)) := by
  rw [glue, glue, add_mulVec, map_add, ← mulVec_mulVec, ← mulVec_mulVec, ZK_mul_ad he.mem,
    ZK_mul_ad he.compl.mem]

theorem isAut_glue (he : Idem e) (hg : Aut g) (hh : Aut h) : Aut (glue e g h) := by
  obtain ⟨g', h1, h2, hg'⟩ := hg.exists_inv
  obtain ⟨h', h3, h4, hh'⟩ := hh.exists_inv
  have i1 : glue e g h * glue e g' h' = 1 := by rw [glue_mul he hg.mem hh.mem, h1, h3, glue_self]
  have i2 : glue e g' h' * glue e g h = 1 := by rw [glue_mul he hg'.mem hh'.mem, h2, h4, glue_self]
  refine ⟨⟨⟨⟨_, _, i1, i2⟩, rfl⟩, fun x => ?_⟩, glue_mem he hg.mem hh.mem⟩
  rw [glue_ad he, glue_mul he (ad_mem_EK _) (ad_mem_EK _), ← hg.hom, ← hh.hom,
      ← glue_mul he hg.mem hh.mem, glue_self]

/-- Restriction to the factor `e`. -/
theorem cut (hg : Aut g) (he : Idem e) : Aut (glue e g 1) := isAut_glue he hg one

end Aut

end

end StrongApprox
