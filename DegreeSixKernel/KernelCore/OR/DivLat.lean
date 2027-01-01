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
public import DegreeSixKernel.KernelCore.Isotropic
public import DegreeSixKernel.KernelCore.Mv.Bound
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lattices over the valuation ring of a local division algebra

Every right lattice over the valuation ring `R` of a discretely valued division algebra `Δ`
is `g R^r`. Hence an integral matrix over `Δ` is conjugate to a matrix over `R`. -/

set_option autoImplicit false
set_option linter.all false

namespace KernelCore.OR

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Loc WithZero Polynomial Matrix

noncomputable section
variable {v : Place}

/-- A bounded family of values containing a nonzero one has a largest member. -/
theorem exists_max_val {X : Type} (P : X → Prop) (f : X → Kv v) (k : ℕ)
    (hb : ∀ x, P x → VDeep v (-k) (f x)) {x₀ : X} (h₀ : P x₀) (hf : f x₀ ≠ 0) :
    ∃ x, P x ∧ f x ≠ 0 ∧ ∀ y, P y → Valued.v (f y) ≤ Valued.v (f x) := by
  classical
  let Q : ℕ → Prop := fun j ↦ ∃ x, P x ∧ ¬ VDeep v ((j : ℤ) - k + 1) (f x)
  have hQ : ∃ j, Q j := by
    obtain ⟨j, hj⟩ := exists_valued_eq hf
    refine ⟨(j + k).toNat, x₀, h₀, fun h ↦ ?_⟩
    rw [VDeep, hj, exp_le_exp] at h; omega
  obtain ⟨x, hx, hxd⟩ := Nat.find_spec hQ
  have hle : VDeep v ((Nat.find hQ : ℤ) - k) (f x) := by
    rcases Nat.eq_zero_or_pos (Nat.find hQ) with h | h
    · rw [h]; simpa using hb x hx
    · by_contra hn
      refine Nat.find_min hQ (m := Nat.find hQ - 1) (by omega) ⟨x, hx, ?_⟩
      rwa [show ((Nat.find hQ - 1 : ℕ) : ℤ) - k + 1 = (Nat.find hQ : ℤ) - k by omega]
  have hge : exp (-((Nat.find hQ : ℤ) - k)) ≤ Valued.v (f x) :=
    not_not.1 (mt vdeep_succ_of_not_le hxd)
  refine ⟨x, hx, fun h ↦ hxd (h ▸ vdeep_null _), fun y hy ↦ le_trans ?_ hge⟩
  rcases Nat.eq_zero_or_pos (Nat.find hQ) with h | h
  · rw [h]; simpa [VDeep] using hb y hy
  · have := Nat.find_min hQ (m := Nat.find hQ - 1) (by omega)
    by_contra hn
    exact this ⟨y, hy, by
      rwa [show ((Nat.find hQ - 1 : ℕ) : ℤ) - k + 1 = (Nat.find hQ : ℤ) - k by omega]⟩

/-- A discretely valued division algebra over `ℚ_v`. -/
structure DV (v : Place) (Δ : Type) [DivisionRing Δ] [Algebra (Kv v) Δ] where
  ν : Δ →* Kv v
  d : ℕ
  d_pos : 0 < d
  scal : ∀ t : Kv v, ν (algebraMap (Kv v) Δ t) = t ^ d
  add : ∀ (a b : Δ) (n : ℤ), VDeep v n (ν a) → VDeep v n (ν b) → VDeep v n (ν (a + b))

namespace DV

variable {Δ : Type} [DivisionRing Δ] [Algebra (Kv v) Δ] (W : DV v Δ)

/-- `a` has depth at least `n`. -/
def Dp' (n : ℤ) (a : Δ) : Prop := VDeep v n (W.ν a)

theorem ν_zero : W.ν 0 = 0 := by
  simpa [zero_pow W.d_pos.ne'] using W.scal 0

theorem ν_ne {a : Δ} (ha : a ≠ 0) : W.ν a ≠ 0 := ((Ne.isUnit ha).map W.ν).ne_zero

theorem ν_inv (a : Δ) : W.ν a⁻¹ = (W.ν a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [W.ν_zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ ha, map_one])

theorem ν_smul (t : Kv v) (a : Δ) : W.ν (t • a) = t ^ W.d * W.ν a := by
  rw [Algebra.smul_def, map_mul, W.scal]

theorem zero' (n : ℤ) : W.Dp' n 0 := by rw [Dp', W.ν_zero]; exact vdeep_null _

theorem one' : W.Dp' 0 1 := by rw [Dp', map_one]; exact vdeep_one

theorem neg' {n : ℤ} {a : Δ} (h : W.Dp' n a) : W.Dp' n (-a) := by
  have h1 : Valued.v (W.ν (-1)) = 1 := by
    have : Valued.v (W.ν (-1)) ^ 2 = 1 := by rw [← map_pow, ← map_pow]; simp
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 this
  rw [Dp', VDeep, ← neg_one_mul, map_mul, map_mul, h1, one_mul]; exact h

theorem add' {n : ℤ} {a b : Δ} (ha : W.Dp' n a) (hb : W.Dp' n b) : W.Dp' n (a + b) :=
  W.add a b n ha hb

theorem mul' {m n : ℤ} {a b : Δ} (ha : W.Dp' m a) (hb : W.Dp' n b) : W.Dp' (m + n) (a * b) := by
  rw [Dp', map_mul]; exact vd_mul ha hb

theorem mul0 {n : ℤ} {a b : Δ} (ha : W.Dp' n a) (hb : W.Dp' 0 b) : W.Dp' n (a * b) := by
  simpa using W.mul' ha hb

theorem mono' {m n : ℤ} {a : Δ} (h : W.Dp' n a) (hmn : m ≤ n) : W.Dp' m a := vd_mono h hmn

/-- The ball of depth `n`. -/
def ball (n : ℤ) : AddSubgroup Δ where
  carrier := {a | W.Dp' n a}
  zero_mem' := W.zero' n
  add_mem' := W.add'
  neg_mem' := W.neg'

theorem sum' {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → Δ} (h : ∀ i ∈ s, W.Dp' n (f i)) :
    W.Dp' n (∑ i ∈ s, f i) := (W.ball n).sum_mem h

theorem smul_pw (j : ℕ) (n : ℤ) (a : Δ) :
    W.Dp' ((j * W.d : ℕ) + n) (pw v j • a) ↔ W.Dp' n a := by
  rw [Dp', W.ν_smul, show pw v j ^ W.d = pw v (j * W.d) from (pow_mul _ _ _).symm]
  exact vdeep_mul_of_eq (valued_pw _)

theorem smul' {t : Kv v} {n : ℤ} {a : Δ} (ht : VDeep v 0 t) (ha : W.Dp' n a) :
    W.Dp' n (t • a) := by
  rw [Dp', W.ν_smul]; exact vd_mul0 (vd_pow ht _) ha

/-- The valuation ring. -/
def R : Subring Δ where
  carrier := {a | W.Dp' 0 a}
  zero_mem' := W.zero' 0
  add_mem' := W.add'
  neg_mem' := W.neg'
  one_mem' := W.one'
  mul_mem' ha hb := W.mul0 ha hb

theorem mem_R {a : Δ} : a ∈ W.R ↔ W.Dp' 0 a := Iff.rfl

theorem inv_mul_mem {a b : Δ} (ha : a ≠ 0) (h : Valued.v (W.ν b) ≤ Valued.v (W.ν a)) :
    a⁻¹ * b ∈ W.R := by
  rw [mem_R, Dp', map_mul, W.ν_inv, ← div_eq_inv_mul]
  exact vdeep_div (W.ν_ne ha) h

/-- Some multiple of `a` by `pw v j` is integral. -/
theorem exists_int (a : Δ) : ∃ j : ℕ, pw v j • a ∈ W.R := by
  obtain ⟨j, hj⟩ := exists_vdeep (W.ν a)
  refine ⟨j, ?_⟩
  have := (W.smul_pw j (-(j * W.d : ℕ)) a).2 (W.mono' hj (neg_le_neg (Int.ofNat_le.2
    (Nat.le_mul_of_pos_right _ W.d_pos))))
  rwa [add_neg_cancel] at this

/-! ## Right lattices -/

variable {r : ℕ}

/-- Every coordinate has depth at least `n`. -/
def VB (n : ℤ) (w : Fin r → Δ) : Prop := ∀ i, W.Dp' n (w i)

def vball (r : ℕ) (n : ℤ) : AddSubgroup (Fin r → Δ) where
  carrier := {w | W.VB n w}
  zero_mem' _ := W.zero' n
  add_mem' ha hb i := W.add' (ha i) (hb i)
  neg_mem' ha i := W.neg' (ha i)

theorem vb_mulVec {m n : ℤ} {A : Matrix (Fin r) (Fin r) Δ} (hA : ∀ i j, W.Dp' m (A i j))
    {w : Fin r → Δ} (hw : W.VB n w) : W.VB (m + n) (A *ᵥ w) := fun i ↦
  (W.ball (m + n)).sum_mem (t := Finset.univ) (f := fun j ↦ A i j * w j) fun j _ ↦ W.mul' (hA i j) (hw j)

theorem exists_mat (A : Matrix (Fin r) (Fin r) Δ) : ∃ k : ℕ, ∀ i j, W.Dp' (-k) (A i j) :=
  let ⟨k, hk⟩ := exists_vdeep_all fun p : Fin r × Fin r ↦ W.ν (A p.1 p.2)
  ⟨k, fun i j ↦ hk (i, j)⟩

theorem mulVec_rs (A : Matrix (Fin r) (Fin r) Δ) (w : Fin r → Δ) (c : Δ) :
    A *ᵥ rs w c = rs (A *ᵥ w) c := by
  ext i; simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- A right `R`-lattice. -/
structure Lat (M : AddSubgroup (Fin r → Δ)) : Prop where
  rs_mem : ∀ w ∈ M, ∀ c ∈ W.R, rs w c ∈ M
  full : ∀ i, ∃ c : Δ, c ≠ 0 ∧ Pi.single i c ∈ M
  bdd : ∃ k : ℕ, ∀ w ∈ M, W.VB (-k) w

/-- The right module generated by a set. -/
def gen (S : Set (Fin r → Δ)) : AddSubgroup (Fin r → Δ) :=
  AddSubgroup.closure {w | ∃ s ∈ S, ∃ c ∈ W.R, rs s c = w}

theorem mem_gen {S : Set (Fin r → Δ)} {s : Fin r → Δ} (hs : s ∈ S) : s ∈ W.gen S :=
  AddSubgroup.subset_closure ⟨s, hs, 1, W.R.one_mem, by ext i; simp⟩

theorem gen_le {S : Set (Fin r → Δ)} {M : AddSubgroup (Fin r → Δ)}
    (h : ∀ s ∈ S, ∀ c ∈ W.R, rs s c ∈ M) : W.gen S ≤ M :=
  (AddSubgroup.closure_le _).2 (by rintro _ ⟨s, hs, c, hc, rfl⟩; exact h s hs c hc)

theorem rs_mem_gen {S : Set (Fin r → Δ)} {w : Fin r → Δ} (hw : w ∈ W.gen S) {c : Δ}
    (hc : c ∈ W.R) : rs w c ∈ W.gen S := by
  induction hw using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s, hs, c', hc', rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨s, hs, c' * c, W.R.mul_mem hc' hc, by ext i; simp [mul_assoc]⟩
  | zero => convert (W.gen S).zero_mem; ext i; simp
  | add x y _ _ a b => convert (W.gen S).add_mem a b; ext i; simp [add_mul]
  | neg x _ a => convert (W.gen S).neg_mem a; ext i; simp

theorem vb_gen {S : Set (Fin r → Δ)} {n : ℤ} (h : ∀ s ∈ S, W.VB n s) {w : Fin r → Δ}
    (hw : w ∈ W.gen S) : W.VB n w :=
  W.gen_le (M := W.vball r n) (fun s hs c hc i ↦ W.mul0 (h s hs i) hc) hw

/-- An additive preimage under `A`. -/
def pre (A : Matrix (Fin r) (Fin r) Δ) (M : AddSubgroup (Fin r → Δ)) :
    AddSubgroup (Fin r → Δ) :=
  M.comap (AddMonoidHom.mk' (fun w ↦ A *ᵥ w) (mulVec_add A))

theorem mem_pre {A : Matrix (Fin r) (Fin r) Δ} {M : AddSubgroup (Fin r → Δ)} {w : Fin r → Δ} :
    w ∈ pre A M ↔ A *ᵥ w ∈ M := Iff.rfl

theorem gen_mulVec {S : Set (Fin r → Δ)} {A : Matrix (Fin r) (Fin r) Δ}
    {M : AddSubgroup (Fin r → Δ)} (hM : ∀ w ∈ M, ∀ c ∈ W.R, rs w c ∈ M)
    (h : ∀ s ∈ S, A *ᵥ s ∈ M) {w : Fin r → Δ} (hw : w ∈ W.gen S) : A *ᵥ w ∈ M :=
  W.gen_le (M := pre A M) (fun s hs c hc ↦ by rw [mem_pre, mulVec_rs]; exact hM _ (h s hs) c hc) hw

/-- `w` is supported in `T`. -/
def Supp (T : Finset (Fin r)) (w : Fin r → Δ) : Prop := ∀ i, i ∉ T → w i = 0

/-- The change of basis sending `ev k` to `u`. -/
theorem exists_step (k : Fin r) (u : Fin r → Δ) (hu : u k ≠ 0) :
    ∃ h : GL (Fin r) Δ, ∀ w, mv h w = Function.update w k 0 + rs u (w k) := by
  obtain ⟨s, -, hs⟩ := exists_cs k (fun i ↦ if i = k then 0 else u i * (u k)⁻¹) (by simp)
  refine ⟨s * dg k (Units.mk0 _ hu), fun w ↦ funext fun i ↦ ?_⟩
  rw [mv_mul, hs, mv_dg, mv_dg]
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi, hu, mul_assoc]

theorem Lat.exists_basis_on {M : AddSubgroup (Fin r → Δ)} (hM : W.Lat M) (T : Finset (Fin r)) :
    ∃ g : GL (Fin r) Δ, (∀ w i, i ∉ T → mv g w i = w i) ∧
      ∀ w, Supp T w → (mv g w ∈ M ↔ W.VB 0 w) := by
  classical
  obtain ⟨K, hK⟩ := hM.bdd
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, fun w i _ ↦ by simp, fun w hw ↦ ?_⟩
    obtain rfl : w = 0 := funext fun i ↦ hw i (by simp)
    simp only [mv_one]
    exact ⟨fun _ _ ↦ W.zero' _, fun _ ↦ M.zero_mem⟩
  | insert k T hk ih =>
    obtain ⟨g, hg, hgM⟩ := ih
    obtain ⟨k', hk'⟩ := W.exists_mat ((g⁻¹ : GL (Fin r) Δ) : Matrix (Fin r) (Fin r) Δ)
    let P : (Fin r → Δ) → Prop := fun w ↦ Supp (insert k T) w ∧ mv g w ∈ M
    obtain ⟨c, hc, hcM⟩ := hM.full k
    have hc0 : mv g⁻¹ (Pi.single k c) k = c := by
      rw [← hg (mv g⁻¹ (Pi.single k c)) k hk, mv_mv_inv]; simp
    obtain ⟨u, ⟨huS, huM⟩, hu0, humax⟩ := exists_max_val P (fun w ↦ W.ν (w k)) (k' + K)
      (fun w hw ↦ by
        have := W.vb_mulVec hk' (hK _ hw.2) k
        change W.Dp' _ (mv g⁻¹ (mv g w) k) at this
        rw [mv_inv_mv] at this
        exact W.mono' this (by push_cast; omega))
      (x₀ := mv g⁻¹ (Pi.single k c)) ⟨fun i hi ↦ by
        have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
        rw [← hg (mv g⁻¹ (Pi.single k c)) i (fun h ↦ hi (Finset.mem_insert_of_mem h)), mv_mv_inv]; simp [hik],
        by simpa using hcM⟩ (by simp only [hc0]; exact W.ν_ne hc)
    have hu : u k ≠ 0 := fun h ↦ hu0 (by simp [h, W.ν_zero])
    obtain ⟨h, hh⟩ := exists_step k u hu
    refine ⟨g * h, fun w i hi ↦ ?_, fun w hw ↦ ?_⟩
    · have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
      rw [mv_mul, hg _ i (fun h ↦ hi (Finset.mem_insert_of_mem h)), hh]
      simp [hik, huS i hi]
    · let w' := Function.update w k 0
      have hw' : Supp T w' := fun i hi ↦ by
        by_cases hik : i = k
        · subst hik; simp [w']
        · simp only [w', Function.update_of_ne hik]
          exact hw i (by simp [hik, hi])
      have hsupp : Supp (insert k T) (mv h w) := fun i hi ↦ by
        have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
        rw [hh]; simp [hik, hw i hi, huS i hi]
      have hsplit : ∀ i, i ≠ k → w' i = w i := fun i hi ↦ Function.update_of_ne hi _ _
      rw [mv_mul]
      constructor
      · intro hin
        have hwk : w k ∈ W.R := by
          have := humax (mv h w) ⟨hsupp, hin⟩
          simp only [hh, Pi.add_apply, Function.update_self, zero_add, rs_apply] at this
          have := W.inv_mul_mem hu this
          rwa [inv_mul_cancel_left₀ hu] at this
        have hrest : mv g w' ∈ M := by
          have := M.sub_mem hin (hM.rs_mem _ huM _ hwk)
          rwa [hh, mv_add, mv_rs, add_sub_cancel_right] at this
        intro i
        by_cases hik : i = k
        · subst hik; exact hwk
        · rw [← hsplit i hik]; exact (hgM w' hw').1 hrest i
      · intro hin
        rw [hh, mv_add, mv_rs]
        refine M.add_mem ((hgM w' hw').2 fun i ↦ ?_) (hM.rs_mem _ huM _ (hin k))
        by_cases hik : i = k
        · subst hik; simp only [w', Function.update_self]; exact W.zero' _
        · rw [hsplit i hik]; exact hin i

/-- Every right lattice is `g R^r`. -/
theorem Lat.exists_basis {M : AddSubgroup (Fin r → Δ)} (hM : W.Lat M) :
    ∃ g : GL (Fin r) Δ, ∀ w, mv g w ∈ M ↔ W.VB 0 w :=
  let ⟨g, _, hg⟩ := hM.exists_basis_on W Finset.univ
  ⟨g, fun w ↦ hg w fun i hi ↦ absurd (Finset.mem_univ i) hi⟩

theorem vb_ev (j : Fin r) : W.VB 0 (ev j) := fun i ↦ by
  rw [ev_apply]; split_ifs
  exacts [W.one', W.zero' _]

/-- Matrices preserving a lattice `g R^r`. -/
theorem stab_iff {M : AddSubgroup (Fin r → Δ)} {g : GL (Fin r) Δ}
    (hg : ∀ w, mv g w ∈ M ↔ W.VB 0 w) (A : Matrix (Fin r) (Fin r) Δ) :
    (∀ w ∈ M, A *ᵥ w ∈ M) ↔ ∀ i j, W.Dp' 0
      ((((g⁻¹ : GL (Fin r) Δ) : Matrix (Fin r) (Fin r) Δ) * A * (g : Matrix (Fin r) (Fin r) Δ)) i j) := by
  set B := (((g⁻¹ : GL (Fin r) Δ) : Matrix (Fin r) (Fin r) Δ) * A * (g : Matrix (Fin r) (Fin r) Δ))
    with hB
  have key : ∀ w, mv g (B *ᵥ w) = A *ᵥ mv g w := fun w ↦ by
    rw [hB, ← mulVec_mulVec, ← mulVec_mulVec]
    exact mv_mv_inv g _
  constructor
  · intro h i j
    have := (hg (B *ᵥ ev j)).1 (by rw [key]; exact h _ ((hg _).2 (W.vb_ev j))) i
    rwa [mulVec_single_one] at this
  · intro h w hw
    rw [← mv_mv_inv g w] at hw ⊢
    rw [← key, hg]
    simpa using W.vb_mulVec h ((hg _).1 hw)

/-- An integral matrix is conjugate to a matrix over `R`. -/
theorem exists_conj {U : Matrix (Fin r) (Fin r) Δ} {p : ℤ[X]} (hp : p.Monic)
    (hU : aeval U p = 0) : ∃ g : GL (Fin r) Δ, ∀ i j, W.Dp' 0
      ((((g⁻¹ : GL (Fin r) Δ) : Matrix (Fin r) (Fin r) Δ) * U * (g : Matrix (Fin r) (Fin r) Δ)) i j) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, fun i ↦ i.elim0⟩
  set N := p.natDegree with hN
  have hN0 : 0 < N := by
    by_contra h
    have : p = 1 := eq_one_of_monic_natDegree_zero hp (by omega)
    rw [this, map_one] at hU
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact one_ne_zero hU
  have hpow : U ^ N = -∑ i ∈ Finset.range N, p.coeff i • U ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, ← hN, hp.coeff_natDegree, one_smul] at hU
    exact eq_neg_of_add_eq_zero_right hU
  let S : Set (Fin r → Δ) := {w | ∃ j < N, ∃ z, W.VB 0 z ∧ (U ^ j) *ᵥ z = w}
  have hS : ∀ j < N, ∀ z, W.VB 0 z → (U ^ j) *ᵥ z ∈ W.gen S := fun j hj z hz ↦
    W.mem_gen ⟨j, hj, z, hz, rfl⟩
  choose K hK using fun j : Fin N ↦ W.exists_mat (U ^ (j : ℕ))
  have hL : W.Lat (W.gen S) :=
    { rs_mem := fun w hw c hc ↦ W.rs_mem_gen hw hc
      full := fun i ↦ ⟨1, one_ne_zero, by have := hS 0 hN0 _ (W.vb_ev i); rwa [pow_zero, one_mulVec] at this⟩
      bdd := ⟨Finset.univ.sup K, fun w hw ↦ W.vb_gen (by
        rintro _ ⟨j, hj, z, hz, rfl⟩
        have := W.vb_mulVec (hK ⟨j, hj⟩) hz
        have hle : K ⟨j, hj⟩ ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ _)
        exact fun i ↦ W.mono' (this i) (by omega)) hw⟩ }
  obtain ⟨g, hg⟩ := hL.exists_basis W
  refine ⟨g, (W.stab_iff hg U).1 fun w hw ↦ W.gen_mulVec hL.rs_mem ?_ hw⟩
  rintro _ ⟨j, hj, z, hz, rfl⟩
  rw [mulVec_mulVec, ← pow_succ']
  rcases Nat.lt_or_ge (j + 1) N with h | h
  · exact hS _ h z hz
  · rw [show j + 1 = N by omega, hpow, neg_mulVec, sum_mulVec]
    refine neg_mem (sum_mem fun i hi ↦ ?_)
    rw [smul_mulVec]
    exact zsmul_mem (hS i (Finset.mem_range.1 hi) z hz) _

end DV

end

end KernelCore.OR
end
