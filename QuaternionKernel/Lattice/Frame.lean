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

public import QuaternionKernel.Lattice.Pair

/-!
# Reduction of nearly self-dual right ideals
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Lattice

open NumberField Module QuaternionKernel.Algebra AddSubgroup

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-- An order, a set of places and the duality constant `k`. -/
structure Frame (a b : K) where
  O : GMod a b
  W : Set (Place K)
  isOrder : QuaternionKernel.IsOrder O
  aniso : Aniso a b
  k : ℕ
  k_ne : k ≠ 0

/-- Removing a fixed right factor from a bounded element. -/
theorem exists_sz_le_of_mul {r : Q K a b} (hr : nrd r ≠ 0) (c : ℝ) :
    ∃ c' : ℝ, ∀ x : V a b, sz (x * ι a b r) ≤ c → sz x ≤ c' := by
  obtain ⟨c', h⟩ := exists_sz_mul_le (a := a) (b := b) c (sz (ι a b (qinv r)))
  exact ⟨c', fun x hx => by
    have := h _ _ hx le_rfl
    rwa [mul_assoc, ← map_mul, mul_qinv hr, map_one, mul_one] at this⟩

/-- A uniform bound over a finite family. -/
theorem exists_forall_finset {α : Type} (s : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ x c c', c ≤ c' → P x c → P x c') (h : ∀ x ∈ s, ∃ c, P x c) :
    ∃ c, 0 ≤ c ∧ ∀ x ∈ s, P x c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨c, hc⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨d, hd, hs⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    refine ⟨max c d, le_max_of_le_right hd, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hmono _ _ _ (le_max_left _ _) hc
    · exact hmono _ _ _ (le_max_right _ _) (hs y hy)

theorem exists_forall_fintype {α : Type} [Fintype α] (P : α → ℝ → Prop)
    (hmono : ∀ x c c', c ≤ c' → P x c → P x c') (h : ∀ x, ∃ c, P x c) :
    ∃ c, 0 ≤ c ∧ ∀ x, P x c :=
  let ⟨c, hc, H⟩ := exists_forall_finset Finset.univ P hmono fun x _ => h x
  ⟨c, hc, fun x => H x (Finset.mem_univ x)⟩

theorem isZ_ψ_of_int {X : AddSubgroup (Q K a b)} (hX : ∀ x ∈ X, IsIntegral ℤ (nrd x))
    {x y : Q K a b} (hx : x ∈ X) (hy : y ∈ X) : IsZ (ψ a b x y) := by
  rw [ψ_apply, trd_star_mul]
  exact isZ_trace (((hX _ (add_mem hx hy)).sub (hX x hx)).sub (hX y hy))

theorem isIntegral_nrd {O : GMod a b} (hO : QuaternionKernel.IsOrder O) {x : Q K a b} (hx : x ∈ O) :
    IsIntegral ℤ (nrd x) :=
  integral_of_inR ((isOrder_iff.1 hO).gintegral hx).1

namespace Frame

variable (F : Frame a b)

/-- The order as an additive group. -/
abbrev A : AddSubgroup (Q K a b) := F.O.toAddSubgroup

/-- The `S`-order. -/
abbrev ord : Ord a b := mkOrd F.W F.aniso F.isOrder

theorem comm : Comm F.A := comm_of_isLat (isLat_of_isOrder F.isOrder)

theorem kK_ne : (F.k : K) ≠ 0 := Nat.cast_ne_zero.2 F.k_ne

/-- `k O`. -/
abbrev kA : AddSubgroup (Q K a b) := pre (sc (F.k : K)⁻¹) F.A

theorem C_ne : F.kA.relIndex F.A ≠ 0 := by
  have h1 : Carries F.k F.kA F.A := fun x hx => by
    have := nat_smul_mem' (mem_pre_sc.1 hx) (F.k * F.k)
    rwa [Nat.cast_mul, mul_smul, smul_inv_smul₀ F.kK_ne] at this
  have h2 : Carries F.k F.A F.kA := fun x hx =>
    mem_pre_sc.2 (by rwa [inv_smul_smul₀ F.kK_ne])
  exact (F.comm.of_carries F.k_ne h1 h2).relIndex_ne_zero F.comm

/-- The rescaled pairing. -/
def ψk : Q K a b →+ Q K a b →+ ℚ := (ψ a b).comp (AddMonoidHom.mulLeft (sc (F.k : K)⁻¹))

theorem ψk_apply (x y : Q K a b) : F.ψk x y = ψ a b ((F.k : K)⁻¹ • x) y := by
  rw [← sc_mul]; rfl

/-- **Covolume bound from duality.** -/
theorem relIndex_le_of_dual {X : AddSubgroup (Q K a b)} (hX : Comm X)
    (h : ∀ x : Q K a b, (∀ y ∈ X, IsZ (ψ a b x y)) → (F.k : K) • x ∈ X) :
    X.relIndex F.A ≤ F.kA.relIndex F.A * F.A.relIndex X := by
  obtain ⟨h0, h1⟩ := relIndex_le_mul (F.comm.relIndex_ne_zero hX) F.C_ne
  rw [mul_comm]
  refine (relIndex_le_of_pairing F.ψk (A := F.A) (A' := X) h0
    (fun x hx y _ hy => ?_) fun x _ H => ?_).2.trans h1
  · rw [ψk_apply, ψ_smul_left]
    exact isZ_ψ_of_int (X := F.A) (fun _ => isIntegral_nrd F.isOrder) hx (mem_pre_sc.1 hy)
  · have := h ((F.k : K)⁻¹ • x) fun y hy => F.ψk_apply x y ▸ H y hy
    rwa [smul_inv_smul₀ F.kK_ne] at this

/-- Admissible lattices: lattices in `O_W` with integral norms whose dual is carried into
them by `k`. -/
structure Adm (X : AddSubgroup (Q K a b)) : Prop where
  sub : ∀ x ∈ X, x ∈ F.ord.R
  comm : Comm X
  int : ∀ x ∈ X, IsIntegral ℤ (nrd x)
  dual : ∀ x : Q K a b, (∀ y ∈ X, IsZ (ψ a b x y)) → (F.k : K) • x ∈ X

theorem adm_A {κ l : ℕ} (hk : F.k = l * κ)
    (hκ : ∀ x : Q K a b, (∀ y ∈ F.O, IsZ (ψ a b x y)) → (κ : K) • x ∈ F.O) : F.Adm F.A :=
  ⟨fun _ hx => ⟨inOS_of_mem hx, inOS_of_mem ((isOrder_iff.1 F.isOrder).gstar hx)⟩, F.comm,
    fun _ => isIntegral_nrd F.isOrder, fun x hx => by
      rw [hk, Nat.cast_mul, mul_smul]; exact nat_smul_mem' (hκ x hx) _⟩

/-- **Reduction.** For every `g` and every admissible `X` there are `γ` and `r` in a fixed
finite set with `γ r ∈ X` and `g⁻¹ γ` bounded. -/
theorem exists_reduce : ∃ (R : Finset (Q K a b)) (c : ℝ), (∀ r ∈ R, nrd r ≠ 0) ∧ 0 ≤ c ∧
    ∀ (g : Ginf a b) (X : AddSubgroup (Q K a b)), F.Adm X →
      ∃ r ∈ R, ∃ γ : F.ord.Γ, γ.1.val * r ∈ X ∧ sz (star g.val * ι a b γ.1.val) ≤ c := by
  obtain ⟨c, hc⟩ := exists_short_of_relIndex F.ord F.comm (F.kA.relIndex F.A)
  obtain ⟨R, hR, hred⟩ := F.ord.reduce one_ne_zero c
  have hR' : ∀ r ∈ R, nrd r ≠ 0 := fun r hr => F.ord.div r (hR r hr).2
  obtain ⟨c', hc', H⟩ := exists_forall_finset R
    (fun r c' => ∀ x : V a b, sz (x * ι a b r) ≤ c → sz x ≤ c')
    (fun _ _ _ hle H x hx => (H x hx).trans hle) fun r hr => exists_sz_le_of_mul (hR' r hr) c
  refine ⟨R, c', hR', hc', fun g X hX => ?_⟩
  obtain ⟨y, hy, hy0, hyc⟩ := hc g X hX.comm (F.relIndex_le_of_dual hX.comm hX.dual)
  obtain ⟨r, hr, γ, rfl⟩ := hred y (hX.sub y hy) hy0
    (by rw [Nat.cast_one, one_mul]; exact hX.int y hy) g hyc
  rw [map_mul, ← mul_assoc] at hyc
  exact ⟨r, hr, γ, hy, H r hr _ hyc⟩

end Frame

/-- Discreteness in terms of an order. -/
theorem finite_of_den_order {O : GMod a b} (hO : QuaternionKernel.IsOrder O) {m : K} (hm : m ≠ 0)
    (c : ℝ) : {γ : SL1 a b | m • γ.val ∈ O ∧ sz (ι a b γ.val) ≤ c}.Finite := by
  obtain ⟨M, hM, -, h⟩ := exists_nat_sandwich (isLat_of_isOrder hO)
  refine Set.Finite.of_finite_image ((finite_of_den (a := a) (b := b)
    (mul_ne_zero (Nat.cast_ne_zero.2 hM : (M : K) ≠ 0) hm) c).subset ?_)
    fun x _ y _ e => SL1.ext e
  rintro _ ⟨γ, ⟨h1, h2⟩, rfl⟩
  exact ⟨by rw [mul_smul]; exact mem_range_β.2 (h _ h1), h2⟩

end

end QuaternionKernel.Lattice
