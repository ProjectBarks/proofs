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

public import ThinPart.Definitions
public import ThinPart.LieArith.Burnside

@[expose] public section

set_option linter.all false

/-!
# Basic facts on brackets given by structure constants

Bilinearity of `ThinPart.br`, the adjoint representation, the Killing form, automorphisms,
and the fact that for an absolutely simple Lie algebra the nonempty products of adjoint
operators span the full matrix algebra over `ℚ`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

section Ring

variable {n : ℕ} {R : Type} [CommRing R] (c : Bracket n R)

theorem ad_mulVec (x y : Vec n R) : ad c x *ᵥ y = br c x y := by
  ext l
  simp only [ad, br, mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The adjoint map as a linear map. -/
def adL : Vec n R →ₗ[R] Mat n R where
  toFun := ad c
  map_add' x y := by ext l j; simp [ad, add_mul, sum_add_distrib]
  map_smul' r x := by ext l j; simp [ad, mul_sum, mul_assoc]

@[simp] theorem adL_apply (x : Vec n R) : adL c x = ad c x := rfl

/-- The bracket as a bilinear map. -/
def brL : Vec n R →ₗ[R] Vec n R →ₗ[R] Vec n R :=
  LinearMap.mk₂ R (br c)
    (fun x x' y => by simp only [← ad_mulVec, ← adL_apply, map_add, add_mulVec])
    (fun r x y => by simp only [← ad_mulVec, ← adL_apply, map_smul, smul_mulVec])
    (fun x y y' => by simp only [← ad_mulVec, mulVec_add])
    (fun r x y => by simp only [← ad_mulVec, mulVec_smul])

@[simp] theorem brL_apply (x y : Vec n R) : brL c x y = br c x y := rfl

theorem br_add_left (x x' y : Vec n R) : br c (x + x') y = br c x y + br c x' y :=
  LinearMap.map_add₂ (brL c) _ _ _

theorem br_add_right (x y y' : Vec n R) : br c x (y + y') = br c x y + br c x y' :=
  (brL c x).map_add _ _

theorem br_smul_left (r : R) (x y : Vec n R) : br c (r • x) y = r • br c x y :=
  LinearMap.map_smul₂ (brL c) _ _ _

theorem br_smul_right (r : R) (x y : Vec n R) : br c x (r • y) = r • br c x y :=
  (brL c x).map_smul _ _

@[simp] theorem br_zero_left (y : Vec n R) : br c 0 y = 0 := LinearMap.map_zero₂ (brL c) _

@[simp] theorem br_zero_right (x : Vec n R) : br c x 0 = 0 := (brL c x).map_zero

theorem br_neg_left (x y : Vec n R) : br c (-x) y = -br c x y := LinearMap.map_neg₂ (brL c) _ _

theorem br_neg_right (x y : Vec n R) : br c x (-y) = -br c x y := (brL c x).map_neg _

theorem br_sub_left (x x' y : Vec n R) : br c (x - x') y = br c x y - br c x' y :=
  LinearMap.map_sub₂ (brL c) _ _ _

theorem br_sub_right (x y y' : Vec n R) : br c x (y - y') = br c x y - br c x y' :=
  (brL c x).map_sub _ _

theorem ad_add (x y : Vec n R) : ad c (x + y) = ad c x + ad c y := (adL c).map_add _ _

theorem ad_smul (r : R) (x : Vec n R) : ad c (r • x) = r • ad c x := (adL c).map_smul _ _

@[simp] theorem ad_zero : ad c (0 : Vec n R) = 0 := (adL c).map_zero

theorem ad_single (i l j : Fin n) : ad c (Pi.single i 1) l j = c i j l := by simp [ad, Pi.single_apply]

theorem br_single (i j l : Fin n) : br c (Pi.single i 1) (Pi.single j 1) l = c i j l := by
  rw [← ad_mulVec, mulVec_single_one]; exact ad_single c i l j

/-- The Killing form as a bilinear map. -/
def kilL : Vec n R →ₗ[R] Vec n R →ₗ[R] R :=
  LinearMap.mk₂ R (killing c)
    (fun x x' y => by simp [killing, ad_add, add_mul])
    (fun r x y => by simp [killing, ad_smul])
    (fun x y y' => by simp [killing, ad_add, mul_add])
    (fun r x y => by simp [killing, ad_smul])

@[simp] theorem kilL_apply (x y : Vec n R) : kilL c x y = killing c x y := rfl

theorem killing_comm (x y : Vec n R) : killing c x y = killing c y x := trace_mul_comm _ _

theorem killing_eq (x y : Vec n R) : killing c x y = x ⬝ᵥ killingMat c *ᵥ y := by
  have : kilL c = toLinearMap₂' R (killingMat c) := (Pi.basisFun R (Fin n)).ext fun i =>
    (Pi.basisFun R (Fin n)).ext fun j => by
      simp [toLinearMap₂'_apply', killingMat]
  rw [← toLinearMap₂'_apply']; exact LinearMap.congr_fun₂ this x y

variable {c}

theorem br_swap (hc : IsSemisimple c) (x y : Vec n R) : br c x y = -br c y x := by
  have := hc.alt (x + y)
  rw [br_add_left, br_add_right, br_add_right, hc.alt, hc.alt, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem ad_br (hc : IsSemisimple c) (x y : Vec n R) :
    ad c (br c x y) = ad c x * ad c y - ad c y * ad c x :=
  toLin'.injective (LinearMap.ext fun z => by
    simp only [toLin'_apply, sub_mulVec, ← mulVec_mulVec, ad_mulVec]
    rw [hc.jacobi]; abel)

theorem killing_br (hc : IsSemisimple c) (x y z : Vec n R) :
    killing c (br c x y) z = killing c x (br c y z) := by
  simp only [killing, ad_br hc, sub_mul, mul_sub, trace_sub, mul_assoc]
  rw [trace_mul_comm (ad c y), mul_assoc]

theorem eq_zero_of_killing (hc : IsSemisimple c) {x : Vec n R}
    (h : ∀ y, killing c x y = 0) : x = 0 := by
  have : x ᵥ* killingMat c = 0 := by
    ext j
    have := h (Pi.single j 1)
    rwa [killing_eq, dotProduct_mulVec, dotProduct_single_one] at this
  have h2 := congrArg (· ᵥ* (killingMat c)⁻¹) this
  simpa [vecMul_vecMul, mul_nonsing_inv _ hc.nondeg] using h2

theorem ad_injective (hc : IsSemisimple c) : Function.Injective (ad c) :=
  (injective_iff_map_eq_zero (adL c)).2 fun x hx =>
    eq_zero_of_killing hc fun y => by
      change ad c x = 0 at hx; simp [killing, hx]

/-! ### Automorphisms -/

theorem mul_ad_of_preserves {g : Mat n R} (hg : PreservesBracket c g) (x : Vec n R) :
    g * ad c x = ad c (g *ᵥ x) * g :=
  toLin'.injective (LinearMap.ext fun y => by
    simp only [toLin'_apply, ← mulVec_mulVec, ad_mulVec]; exact hg x y)

theorem preserves_of_mul_ad {g : Mat n R} (hg : ∀ x, g * ad c x = ad c (g *ᵥ x) * g) :
    PreservesBracket c g := fun x y => by
  simp only [← ad_mulVec, mulVec_mulVec, hg]

theorem ad_mulVec_units {g : (Mat n R)ˣ} (hg : PreservesBracket c (g : Mat n R))
    (x : Vec n R) : ad c ((g : Mat n R) *ᵥ x) = g * ad c x * (g⁻¹ : (Mat n R)ˣ) := by
  rw [mul_ad_of_preserves hg, Units.mul_inv_cancel_right]

theorem preserves_one : PreservesBracket c (1 : Mat n R) := fun x y => by simp

theorem preserves_mul {g h : Mat n R} (hg : PreservesBracket c g) (hh : PreservesBracket c h) :
    PreservesBracket c (g * h) := fun x y => by simp only [← mulVec_mulVec, hh x y]; exact hg _ _

theorem preserves_inv {g : (Mat n R)ˣ} (hg : PreservesBracket c (g : Mat n R)) :
    PreservesBracket c ((g⁻¹ : (Mat n R)ˣ) : Mat n R) := fun x y => by
  have := hg (((g⁻¹ : (Mat n R)ˣ) : Mat n R) *ᵥ x) (((g⁻¹ : (Mat n R)ˣ) : Mat n R) *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  rw [← this, mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem killing_mulVec {g : (Mat n R)ˣ} (hg : PreservesBracket c (g : Mat n R))
    (x y : Vec n R) : killing c ((g : Mat n R) *ᵥ x) ((g : Mat n R) *ᵥ y) = killing c x y := by
  rw [killing, killing, ad_mulVec_units hg, ad_mulVec_units hg]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (ad c x), ← mul_assoc, trace_units_conj]

/-- The automorphism group of a bracket. -/
def autGroup (c : Bracket n R) : Subgroup (Mat n R)ˣ where
  carrier := {g | PreservesBracket c (g : Mat n R)}
  one_mem' := preserves_one
  mul_mem' := preserves_mul
  inv_mem' := preserves_inv

/-! ### Change of coefficients -/

variable {S : Type} [CommRing S] (f : R →+* S)

theorem ad_map (x : Vec n R) : ad (c.map f) (f ∘ x) = (ad c x).map f := by
  ext l j; simp [ad, Bracket.map]

theorem br_map (x y : Vec n R) : br (c.map f) (f ∘ x) (f ∘ y) = f ∘ br c x y := by
  rw [← ad_mulVec, ← ad_mulVec, ad_map]; ext i; exact (f.map_mulVec _ _ i).symm

theorem comp_single (i : Fin n) : (f ∘ (Pi.single i 1 : Vec n R)) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]

theorem killingMat_map : killingMat (c.map f) = (killingMat c).map f := by
  ext i j
  simp only [killingMat, of_apply, map_apply, killing, ← comp_single f, ad_map,
    ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace f _).symm

end Ring

/-! ### Absolutely simple algebras -/

section Simple

variable {k : Type} [Field k] {D : ℕ} {c : Bracket D k}

theorem exists_br_ne_zero (hc : IsAbsSimple c) : ∃ x y, br c x y ≠ 0 := by
  by_contra! h
  let x : Vec D k := Pi.single ⟨0, hc.1⟩ 1
  have h0 : ad c x = 0 := toLin'.injective (LinearMap.ext fun y => by simp [ad_mulVec, h])
  have := ad_injective hc.2.1 (h0.trans (ad_zero c).symm)
  simpa [x] using congrFun this ⟨0, hc.1⟩

/-- Products of one or more adjoint operators. -/
def adWords (c : Bracket D k) : Set (Mat D k) := Subsemigroup.closure (Set.range (ad c))

theorem ad_mem_adWords (x : Vec D k) : ad c x ∈ adWords c := Subsemigroup.subset_closure ⟨x, rfl⟩

theorem smul_mem_adWords {a : Mat D k} (ha : a ∈ adWords c) (r : k) : r • a ∈ adWords c := by
  induction ha using Subsemigroup.closure_induction with
  | mem a ha => obtain ⟨x, rfl⟩ := ha; rw [← ad_smul]; exact ad_mem_adWords _
  | mul a b _ _ ha _ => rw [← smul_mul_assoc]; exact Subsemigroup.mul_mem _ ha ‹_›

theorem irred_ad (hc : IsAbsSimple c) :
    Irred ((fun M : Mat D k => M.map (algebraMap k (AlgebraicClosure k))) ''
      Set.range (ad c)) := by
  intro W hW
  refine hc.2.2 W fun x y hy => ?_
  rw [← ad_mulVec, ← adL_apply, pi_eq_sum_univ' x, map_sum, sum_mulVec]
  refine sum_mem fun i _ => ?_
  rw [map_smul, smul_mulVec, adL_apply, ← comp_single (algebraMap k _), ad_map]
  exact W.smul_mem _ (hW _ ⟨_, ⟨_, rfl⟩, rfl⟩ y hy)

theorem eq_one_or_mem_adWords {M : Mat D k} (hM : M ∈ Submonoid.closure (Set.range (ad c))) :
    M = 1 ∨ M ∈ adWords c := by
  induction hM using Submonoid.closure_induction with
  | mem M hM => exact .inr (Subsemigroup.subset_closure hM)
  | one => exact .inl rfl
  | mul M N _ _ h1 h2 =>
    rcases h1 with rfl | h1
    · rwa [one_mul]
    rcases h2 with rfl | h2
    · rw [mul_one]; exact .inr h1
    exact .inr (Subsemigroup.mul_mem _ h1 h2)

/-- For an absolutely simple Lie algebra, nonempty products of adjoint operators generate all
matrices additively. -/
theorem closure_adWords_eq_top (hc : IsAbsSimple c) : AddSubgroup.closure (adWords c) = ⊤ := by
  let G := AddSubgroup.closure (adWords c)
  have hG : ∀ a ∈ adWords c, a ∈ G := fun a ha => AddSubgroup.subset_closure ha
  -- an additive map sending words into `G` sends `G` into `G`
  have hmap : ∀ f : Mat D k →+ Mat D k, (∀ a ∈ adWords c, f a ∈ G) → ∀ a ∈ G, f a ∈ G :=
    fun f hf a ha => (AddSubgroup.closure_le (G.comap f)).2 hf ha
  let I : Submodule k (Mat D k) :=
    { G with
      smul_mem' := fun r a ha => hmap (DistribSMul.toAddMonoidHom _ r)
        (fun a ha => hG _ (smul_mem_adWords ha r)) a ha }
  have hspan := span_closure_eq_top _ (irred_ad hc)
  have hind : ∀ f : Mat D k →ₗ[k] Mat D k,
      (∀ M ∈ Submonoid.closure (Set.range (ad c)), f M ∈ I) → ∀ M, f M ∈ I := fun f hf M => by
    have : Submodule.span k (Submonoid.closure (Set.range (ad c)) : Set (Mat D k)) ≤
      I.comap f := Submodule.span_le.2 hf
    exact this (hspan ▸ Submodule.mem_top)
  obtain ⟨x, y, hxy⟩ := exists_br_ne_zero hc
  have h0 : ad c x ≠ 0 := fun h => hxy (by rw [← ad_mulVec, h, zero_mulVec])
  obtain ⟨i, j, hij⟩ : ∃ i j, ad c x i j ≠ 0 := by
    by_contra! h; exact h0 (Matrix.ext h)
  have hleft : ∀ M : Mat D k, M * ad c x ∈ G := hind (LinearMap.mulRight k (ad c x)) fun M hM => by
    change M * ad c x ∈ G
    rcases eq_one_or_mem_adWords hM with rfl | h
    · rw [one_mul]; exact hG _ (ad_mem_adWords x)
    · exact hG _ (Subsemigroup.mul_mem _ h (ad_mem_adWords x))
  have hright : ∀ b ∈ G, ∀ M : Mat D k, b * M ∈ G := fun b hb =>
    hind (LinearMap.mulLeft k b) fun M hM => by
      change b * M ∈ G
      rcases eq_one_or_mem_adWords hM with rfl | h
      · rwa [mul_one]
      · exact hmap (AddMonoidHom.mulRight M) (fun a ha => hG _ (Subsemigroup.mul_mem _ ha h)) b hb
  have htop : ∀ M, M ∈ I := fun M => by
    rw [matrix_eq_sum_single M]
    refine sum_mem fun p _ => sum_mem fun q _ => ?_
    have := hright _ (hleft (single p i 1)) (single j q ((ad c x i j)⁻¹ * M p q))
    rwa [single_mul_mul_single, one_mul, ← mul_assoc, mul_inv_cancel₀ hij, one_mul] at this
  exact eq_top_iff.2 fun M _ => htop M

theorem span_adWords (hc : IsAbsSimple c) :
    Submodule.span k (adWords c) = ⊤ :=
  eq_top_iff.2 fun M _ => (AddSubgroup.closure_le (Submodule.span k (adWords c)).toAddSubgroup).2
    Submodule.subset_span (closure_adWords_eq_top hc ▸ AddSubgroup.mem_top M)

end Simple

end

end LieArith
