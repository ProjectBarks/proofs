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

public import FunctionFieldKernel.Trees.Lat

/-!
# Counting cosets of a right ideal in `M₂(K)`

`Col n R` says that at most `n` colours separate points unless they are related by `R`.
If `g ∈ GL₂(K)` is integral, the cosets of `g M₂(𝒪)` in `M₂(𝒪)` need at most
`q ^ (-2 dex g)` colours.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace LatticeAction

open KernelCore.Trees

/-- At most `n` colours, with equally coloured points related by `R`. -/
def Col {ι : Type} (n : ℕ) (R : ι → ι → Prop) : Prop :=
  ∃ (C : Type) (_ : Finite C) (f : ι → C), Nat.card C ≤ n ∧ ∀ i j, f i = f j → R i j

namespace Col

variable {ι : Type} {n m : ℕ} {R R' : ι → ι → Prop}

theorem of {C : Type} [Finite C] (f : ι → C) (hc : Nat.card C ≤ n)
    (h : ∀ i j, f i = f j → R i j) : Col n R := ⟨C, inferInstance, f, hc, h⟩

theorem one (h : ∀ i j, R i j) : Col 1 R := of (fun _ => ()) (by simp) fun i j _ => h i j

theorem mono (h : Col n R) (hn : n ≤ m) (hR : ∀ i j, R i j → R' i j) : Col m R' :=
  let ⟨_, _, f, hc, hf⟩ := h; of f (hc.trans hn) fun i j e => hR i j (hf i j e)

theorem and (h : Col n R) (h' : Col m R') : Col (n * m) fun i j => R i j ∧ R' i j :=
  let ⟨_, _, f, hc, hf⟩ := h
  let ⟨_, _, f', hc', hf'⟩ := h'
  of (fun i => (f i, f' i)) (by rw [Nat.card_prod]; exact Nat.mul_le_mul hc hc')
    fun i j e => ⟨hf i j (congrArg Prod.fst e), hf' i j (congrArg Prod.snd e)⟩

theorem exists_ne [Finite ι] (h : Col n R) (hn : n < Nat.card ι) : ∃ i j, i ≠ j ∧ R i j := by
  obtain ⟨C, _, f, hc, hf⟩ := h
  have : ¬ Function.Injective f := fun hi =>
    absurd ((Nat.card_le_card_of_injective f hi).trans hc) (not_le.2 hn)
  obtain ⟨i, j, e, hne⟩ := Function.not_injective_iff.1 this
  exact ⟨i, j, hne, hf i j e⟩

end Col

variable {K : Type} [Field K] [DVal K]

/-- The obstruction to `Into B l`. -/
def obs (B : R2 K) : Line K → Res K × Res K
  | some s => (B 0 0 - s * B 1 0, B 0 1 - s * B 1 1)
  | none => (B 1 0, B 1 1)

theorem inv_nb_mul_iff' {A : M2 K} (hA : MBd 0 A) (l : Line K) :
    MBd 0 (mat (nb l)⁻¹ * A) ↔ Into (red A) l := by
  have ha : MBd 0 (adj (nbM l)) := mbd_adj.2 (mbd_nbM l)
  rw [mat_inv, mat_nb, det_nbM, Matrix.smul_mul, ← adj_nbR_mul_eq_zero, ← red_nbM,
    ← red_adj (mbd_nbM l), ← red_mul ha hA, red_eq_zero (ha.mul hA)]
  have := mbd_smul (inv_ne_zero (unif_ne (K := K))) (k := -1) (A := adj (nbM l) * A)
  rwa [ex_inv, ex_unif] at this

theorem into_sub {A B : M2 K} (hA : MBd 0 A) (hB : MBd 0 B) {l : Line K}
    (h : obs (red A) l = obs (red B) l) : Into (red (A - B)) l := by
  have e : ∀ i j, red (A - B) i j = red A i j - red B i j := fun i j => res_sub (hA i j) (hB i j)
  cases l with
  | none =>
    simp only [obs, Prod.mk.injEq] at h
    simp only [Into, e, h, sub_self, and_self]
  | some s =>
    simp only [obs, Prod.mk.injEq] at h
    simp only [Into, e]
    exact ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- The index of `g M₂(𝒪)` in `M₂(𝒪)` is at most `q ^ (-2 dex g)`. -/
theorem col_int {ι : Type} (n : ℕ) : ∀ (g : G2 K), MBd 0 (mat g) → dex g = -n →
    ∀ A : ι → M2 K, (∀ i, MBd 0 (A i)) →
      Col (qres K ^ (2 * n)) fun i j => MBd 0 (mat g⁻¹ * (A i - A j)) := by
  induction n with
  | zero =>
    intro g hg hd A hA
    have h1 : MBd 0 (mat g⁻¹) :=
      mbd_of_len_zero (by rw [len_inv]; exact len_eq_zero_of hg (by simpa using hd))
        (by rw [dex_inv, hd]; simp)
    exact (Col.one fun i j => h1.mul ((hA i).sub (hA j))).mono (by simp) fun _ _ h => h
  | succ n ih =>
    intro g hg hd A hA
    have hdet : (red (mat g)).det = 0 := by
      rw [red_det hg, res_eq_zero hg.det, bd_iff (det_ne g)]
      unfold dex at hd; omega
    obtain ⟨l, hl⟩ := exists_into hdet
    let f : ι → Res K × Res K := fun i => obs (red (A i)) l
    let r : ι → ι := fun i => haveI : Nonempty ι := ⟨i⟩; Classical.epsilon fun j => f j = f i
    have hr : ∀ i, f (r i) = f i := fun i => haveI : Nonempty ι := ⟨i⟩; Classical.epsilon_spec (p := fun j => f j = f i) ⟨i, rfl⟩
    let B : ι → M2 K := fun i => mat (nb l)⁻¹ * (A i - A (r i))
    have hB : ∀ i, MBd 0 (B i) := fun i =>
      (inv_nb_mul_iff' ((hA i).sub (hA _)) l).2 (into_sub (hA i) (hA _) (hr i).symm)
    have h1 : Col (qres K ^ 2) fun i j => f i = f j :=
      Col.of f (by rw [Nat.card_prod, sq]; exact le_rfl) fun _ _ h => h
    have h2 := ih ((nb l)⁻¹ * g) ((inv_nb_mul_iff hg l).2 hl)
      (by rw [dex_mul, dex_inv, dex_nb, hd]; push_cast; ring) B hB
    refine (h1.and h2).mono (le_of_eq (by ring)) fun i j ⟨e, h⟩ => ?_
    have er : r i = r j := by simp only [r, e]
    have eB : B i - B j = mat (nb l)⁻¹ * (A i - A j) := by
      simp only [B, er, ← Matrix.mul_sub, sub_sub_sub_cancel_right]
    rwa [eB, ← mul_assoc, ← mat_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right] at h

theorem mbd_scale (k t : ℤ) {A : M2 K} : MBd (t - k) (unif K ^ k • A) ↔ MBd t A := by
  have := mbd_smul (zpow_ne_zero k (unif_ne (K := K))) (k := t) (A := A)
  rwa [ex_zpow, ex_unif, show k * -1 + t = t - k by ring] at this

/-- Cosets of `ϖ^(-c) e M₂(𝒪)` inside the matrices of exponent at most `b`, where `e` is the
normalized representative of `x`. -/
theorem col_lat {ι : Type} (x : Vert K) (c b : ℕ) (hb : dst (root K) x + c ≤ b)
    (A : ι → M2 K) (hA : ∀ i, MBd b (A i)) :
    Col (qres K ^ (2 * (2 * b - 2 * c + 1)))
      fun i j => MBd c (mat (nrep x)⁻¹ * (A i - A j)) := by
  have hd := dex_nrep x
  have hlen : len (nrep x) = dst (root K) x := by rw [← dst_root, vert_nrep]
  have hl := len_eq (nrep x)
  set g := scale ((b : ℤ) - c) (nrep x) with hg
  have hdg : dex g = -2 * ((b : ℤ) - c) + dex (nrep x) := dex_scale _ _
  have hmg : MBd 0 (mat g) := (mbd_iff (det_ne g)).2 (by rw [hg, top_scale]; omega)
  have h := col_int (-dex g).toNat g hmg (by omega) (fun i => unif K ^ (b : ℤ) • A i)
    fun i => by simpa using (mbd_scale b b).2 (hA i)
  refine h.mono (Nat.pow_le_pow_right (by have := two_le_qres K; omega) (by omega))
    fun i j h => ?_
  have hinv : mat g⁻¹ = unif K ^ (-((b : ℤ) - c)) • mat (nrep x)⁻¹ := by
    have : mat g * (unif K ^ (-((b : ℤ) - c)) • mat (nrep x)⁻¹) = 1 := by
      change (unif K ^ ((b : ℤ) - c) • mat (nrep x)) * _ = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ unif_ne, add_neg_cancel,
        zpow_zero, one_smul, mat_mul_inv]
    calc mat g⁻¹ = mat g⁻¹ * (mat g * (unif K ^ (-((b : ℤ) - c)) • mat (nrep x)⁻¹)) := by
          rw [this, mul_one]
      _ = _ := by rw [← mul_assoc, mat_inv_mul, one_mul]
  rw [hinv, ← smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ unif_ne,
    show -((b : ℤ) - c) + b = c by ring] at h
  exact (mbd_scale c c).1 (by simpa using h)

/-- An element of `ϖ^(-c) e M₂(𝒪)` is close to `x`. -/
theorem dst_le_of_lat {x : Vert K} {g : G2 K} {c : ℤ} (h : MBd c (mat (nrep x)⁻¹ * mat g)) :
    (dst x (vert g) : ℤ) ≤ 2 * c - dex g := by
  have := len_le_of_mbd (g := (nrep x)⁻¹ * g) h
  rw [dex_mul, dex_inv] at this
  have := dex_nrep x
  rw [← vert_nrep x, dst_vert]; omega

theorem dex_le_of_lat {x : Vert K} {g : G2 K} {c : ℤ} (h : MBd c (mat (nrep x)⁻¹ * mat g)) :
    dex g ≤ 2 * c := by
  have := dst_le_of_lat h; omega

end LatticeAction

end
