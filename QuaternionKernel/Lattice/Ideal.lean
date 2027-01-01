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

public import QuaternionKernel.Lattice.Frame

/-!
# Right ideals generated at the places of `W` by an element of unit norm
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Lattice

open NumberField QuaternionKernel.Algebra

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K} {O : GMod a b} {W : Set (Place K)}

theorem inOS_star' (hO : QuaternionKernel.IsOrder O) {x : Q K a b} (hx : InOS O W x) : InOS O W (star x) :=
  let ⟨s, hs, h⟩ := hx
  ⟨s, hs, by rw [gsmul, ← star_smul', ← gsmul]; exact (isOrder_iff.1 hO).gstar h⟩

theorem inOS_smul (t : 𝓞 K) {x : Q K a b} (hx : InOS O W x) : InOS O W ((t : K) • x) :=
  let ⟨s, hs, h⟩ := hx
  ⟨s, hs, by rw [← gsmul, smul_comm]; exact O.smul_mem t h⟩

theorem inOS_of_smul {s : 𝓞 K} (hs : Supp W s) {x : Q K a b} (h : InOS O W ((s : K) • x)) :
    InOS O W x :=
  let ⟨t, ht, h⟩ := h
  ⟨t * s, ht.mul hs, by rwa [mul_smul, gsmul s]⟩

/-- An element integral at every place lies in `O`. -/
theorem mem_of_inOS_compl {x : Q K a b} (h : InOS O W x) (h' : InOS O Wᶜ x) : x ∈ O := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, h'⟩ := h'
  refine mem_of_forall_locz fun v => ?_
  by_cases hv : v ∈ W
  · exact ⟨t, fun e => ht.2 v e hv, h'⟩
  · exact ⟨s, fun e => hv (hs.2 v e), h⟩

theorem mem_of_inOS_empty {x : Q K a b} (h : InOS O ∅ x) : x ∈ O :=
  let ⟨s, hs, h⟩ := h
  mem_of_forall_locz fun v => ⟨s, hs.2 v, h⟩

variable (O W) in
/-- `O_W` as an additive group. -/
def osg : AddSubgroup (Q K a b) where
  carrier := {x | InOS O W x}
  add_mem' := inOS_add
  zero_mem' := inOS_of_mem O.zero_mem
  neg_mem' := inOS_neg

variable (O W) in
/-- The elements of `O_W` that lie in `e O` at the places of `W`. -/
def gen (e : Q K a b) : AddSubgroup (Q K a b) := osg O W ⊓ pre (qinv e) (osg O Wᶜ)

theorem mem_gen {e y : Q K a b} : y ∈ gen O W e ↔ InOS O W y ∧ InOS O Wᶜ (qinv e * y) :=
  Iff.rfl

theorem mul_mem_gen {e z : Q K a b} (he : InOS O W e) (hn : nrd e ≠ 0) (hO : QuaternionKernel.IsOrder O)
    (hz : z ∈ O) : e * z ∈ gen O W e :=
  mem_gen.2 ⟨he.mul hO (inOS_of_mem hz), by
    rw [← mul_assoc, qinv_mul hn, one_mul]; exact inOS_of_mem hz⟩

section Gen

variable {e : Q K a b} {c : 𝓞 K}

theorem mem_gen_of {y : Q K a b} (hc : (c : K) = nrd e) (hcW : Supp Wᶜ c) (hy : InOS O W y)
    (h : star e * y ∈ O) : y ∈ gen O W e :=
  mem_gen.2 ⟨hy, c, hcW, by rwa [gsmul, hc, qinv, smul_mul_assoc, smul_inv_smul₀ (hc ▸ int_ne_zero hcW.1)]⟩

/-- A denominator of `e` carries `gen O W e` and `O` into each other. -/
theorem exists_supp_gen (hO : QuaternionKernel.IsOrder O) (he : InOS O W e) (hc : (c : K) = nrd e)
    (hcW : Supp Wᶜ c) : ∃ s : 𝓞 K, Supp W s ∧ (∀ y ∈ gen O W e, (s : K) • y ∈ O) ∧
      ∀ y ∈ O, (s : K) • y ∈ gen O W e := by
  obtain ⟨s, hs, h⟩ := he
  rw [gsmul] at h
  refine ⟨s, hs, fun y hy => mem_of_inOS_compl (inOS_smul s hy.1) ?_, fun y hy =>
    mem_gen_of hc hcW (inOS_smul s (inOS_of_mem hy)) ?_⟩
  · have := (inOS_of_mem (W := Wᶜ) h).mul hO (mem_gen.1 hy).2
    rwa [smul_mul_assoc, ← mul_assoc, mul_qinv (hc ▸ int_ne_zero hcW.1), one_mul] at this
  · rw [mul_smul_comm, ← smul_mul_assoc, ← star_smul']
    exact hO.mul_mem _ ((isOrder_iff.1 hO).gstar h) _ hy

theorem comm_gen (hO : QuaternionKernel.IsOrder O) (he : InOS O W e) (hc : (c : K) = nrd e)
    (hcW : Supp Wᶜ c) : Comm (gen O W e) := by
  obtain ⟨s, hs, h1, h2⟩ := exists_supp_gen hO he hc hcW
  obtain ⟨m, hm, c1⟩ := exists_carries_of_int (Y := O.toAddSubgroup) hs.1
    (fun t y hy => by rw [← gsmul]; exact O.smul_mem t hy) h1
  obtain ⟨n, hn, c2⟩ := exists_carries_of_int (X := O.toAddSubgroup) hs.1
    (fun t y hy => mem_gen.2 ⟨inOS_smul t hy.1, by rw [mul_smul_comm]; exact inOS_smul t (mem_gen.1 hy).2⟩)
    h2
  exact (comm_of_isLat (isLat_of_isOrder hO)).of_carries (mul_ne_zero hn hm) (c1.mul_left n)
    (mul_comm m n ▸ c2.mul_left m)

/-- The dual of `gen O W e` is carried into it by the duality constant of `O`. -/
theorem dual_gen (hO : QuaternionKernel.IsOrder O) (he : InOS O W e) (hc : (c : K) = nrd e)
    (hcW : Supp Wᶜ c) {κ : ℕ}
    (hκ : ∀ x : Q K a b, (∀ y ∈ O, IsZ (ψ a b x y)) → (κ : K) • x ∈ O) (x : Q K a b)
    (hx : ∀ y ∈ gen O W e, IsZ (ψ a b x y)) : (κ : K) • x ∈ gen O W e := by
  obtain ⟨s, hs, -, h2⟩ := exists_supp_gen hO he hc hcW
  refine mem_gen_of hc hcW (inOS_of_smul hs (inOS_of_mem ?_)) ?_
  · rw [smul_comm]; exact hκ _ fun y hy => by rw [ψ_smul_left]; exact hx _ (h2 y hy)
  · rw [mul_smul_comm]
    exact hκ _ fun y hy => by
      rw [← ψ_mul_right]; exact hx _ (mul_mem_gen he (hc ▸ int_ne_zero hcW.1) hO hy)

end Gen

/-- The frame of an order with the duality constant of `O`. -/
def frameOf (hO : QuaternionKernel.IsOrder O) (hA : Aniso a b) (W : Set (Place K)) {κ : ℕ} (hκ : κ ≠ 0) :
    Frame a b := ⟨O, W, hO, hA, κ, hκ⟩

theorem exists_dual_den_of_aniso (hO : QuaternionKernel.IsOrder O) (hA : Aniso a b) :
    ∃ κ : ℕ, κ ≠ 0 ∧ ∀ x : Q K a b, (∀ y ∈ O, IsZ (ψ a b x y)) → (κ : K) • x ∈ O :=
  exists_dual_den (fun e => one_ne_zero (congrArg (·.imI) (hA ⟨0, 1, 0, 0⟩ (by simp [nrd, e]))))
    (fun e => one_ne_zero (congrArg (·.imJ) (hA ⟨0, 0, 1, 0⟩ (by simp [nrd, e])))) hO

end

end QuaternionKernel.Lattice
