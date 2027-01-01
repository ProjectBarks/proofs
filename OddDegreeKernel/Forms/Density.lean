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

public import OddDegreeKernel.Forms.Lift
public import OddDegreeKernel.Forms.LocalCount
import all OddDegreeKernel.Forms.Lift
import all OddDegreeKernel.Forms.LocalCount

/-!
# The congruence condition and its density

For a family with modulus `N` and a fixed form `A`, `Φ A` consists of the residues modulo
`q = N rad(N)` of the matrices `B = A + N M` of determinant one such that `A⁻¹ M` is good
modulo every prime dividing `N`: a root of the residue of `g` at inert primes, and in the class
of the reference form at the primes of `Qv`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Density

open Matrix Finset Polynomial Inputs LayerPart.Pencil LayerPart.Lift

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {R : Req n}

/-- The product of the primes dividing `N`. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

theorem rad_pos (N : ℕ) : 0 < rad N := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem dvd_rad {N p : ℕ} (hp : p ∈ N.primeFactors) : p ∣ rad N := dvd_prod_of_mem _ hp

theorem mem_of_mem_Qv (F : Fam R) {v : ℕ} (hv : v ∈ R.Qv) : v ∈ F.N.primeFactors := by
  refine Nat.mem_primeFactors.2 ⟨(R.adm v hv).1, Nat.dvd_of_factorization_pos ?_, F.fits.1⟩
  rw [F.fits.2.2.2 v hv]; exact Nat.one_le_iff_ne_zero.1 R.k0_pos

/-- The local condition on `U = A⁻¹ M`. -/
def Good (F : Fam R) (p : ℕ) (A U : Mat n (ZMod p)) : Prop :=
  if p ∈ R.Qv then GoodSplit (castP (ZMod p) (F.res p)) A U
  else (castP (ZMod p) (F.res p)).Monic ∧ (castP (ZMod p) (F.res p)).natDegree = n ∧
    GoodIrr (castP (ZMod p) (F.res p)) A U

theorem Good.conj {F : Fam R} {p : ℕ} {A U h k : Mat n (ZMod p)} (hG : Good F p A U)
    (hhk : h * k = 1) (hkh : k * h = 1) (hA : hᵀ * A * h = A) : Good F p A (h * U * k) := by
  have hU : h * U * k * h = h * U := by rw [mul_assoc, hkh, mul_one]
  unfold Good at *
  by_cases hQ : p ∈ R.Qv
  · rw [ite_eq_left hQ] at hG ⊢
    obtain ⟨K, h1, h2⟩ := hG
    refine ⟨h * K, ?_, ?_⟩
    · rw [← mul_assoc, hU, mul_assoc, h1, mul_assoc]
    · rw [← h2]; conv_rhs => rw [← hA]
      simp only [transpose_mul, mul_assoc]
  · rw [ite_eq_right hQ] at hG ⊢
    refine ⟨hG.1, hG.2.1, ?_, ?_⟩
    · have hA' : kᵀ * A * k = A := by
        calc kᵀ * A * k = (h * k)ᵀ * A * (h * k) := by
              conv_lhs => rw [← hA]
              simp only [transpose_mul, mul_assoc]
          _ = A := by rw [hhk]; simp
      have := hG.2.2.1.congr (K := k) (V := h * U * k) (by rw [← mul_assoc, ← mul_assoc, hkh, one_mul])
      rwa [hA'] at this
    · have := aeval_mul_eq hU (castP (ZMod p) (F.res p))
      rw [hG.2.2.2, mul_zero] at this
      rw [← mul_one (aeval _ _), ← hhk, ← mul_assoc, this, zero_mul]

/-- The local condition on the quotient `M`. -/
def Loc (F : Fam R) (A : Mat n ℤ) (p : ℕ) (M : Mat n ℤ) : Prop :=
  Good F p (castM (ZMod p) A) (castM (ZMod p) (A.adjugate * M))

/-- The global condition on `B`. -/
def Cond (F : Fam R) (A B : Mat n ℤ) : Prop :=
  ∃ M : Mat n ℤ, M.IsSymm ∧ B = A + (F.N : ℤ) • M ∧ ∀ p ∈ F.N.primeFactors, Loc F A p M

theorem Loc.congr {F : Fam R} {A M M' : Mat n ℤ} {p : ℕ} (h : Loc F A p M)
    (e : castM (ZMod p) M = castM (ZMod p) M') : Loc F A p M' := by
  unfold Loc at *; rwa [castM_mul, ← e, ← castM_mul]

theorem N_pos (F : Fam R) : 0 < F.N := Nat.pos_of_ne_zero F.fits.1

theorem q_pos (F : Fam R) : 0 < F.N * rad F.N := Nat.mul_pos (N_pos F) (rad_pos _)

theorem Cond.isSymm {F : Fam R} {A B : Mat n ℤ} (hA : A.IsSymm) (h : Cond F A B) : B.IsSymm := by
  obtain ⟨M, hM, rfl, -⟩ := h; exact hA.add (hM.smul _)

theorem Cond.congr {F : Fam R} {A B B' : Mat n ℤ} (hA : A.IsSymm) (h : Cond F A B)
    (hB' : B'.IsSymm) (e : ∀ i j, ((F.N * rad F.N : ℕ) : ℤ) ∣ B' i j - B i j) :
    Cond F A B' := by
  obtain ⟨D, hD, hDe⟩ := (hB'.sub (h.isSymm hA)).exists_eq_smul _ e
  obtain ⟨M, hM, rfl, hL⟩ := h
  refine ⟨M + (rad F.N : ℤ) • D, hM.add (hD.smul _), ?_, fun p hp => (hL p hp).congr ?_⟩
  · rw [smul_add, smul_smul, ← Nat.cast_mul, ← hDe]; abel
  · refine castM_eq_iff.2 fun i j => (Int.natCast_dvd_natCast.2 (dvd_rad hp)).trans ?_
    exact ⟨-D i j, by change M i j - (M i j + rad F.N * D i j) = _; ring⟩

theorem adj_mul_self {A : Mat n ℤ} (hA : A.det = 1) : A.adjugate * A = 1 := by
  rw [adjugate_mul, hA, one_smul]

theorem self_mul_adj {A : Mat n ℤ} (hA : A.det = 1) : A * A.adjugate = 1 := by
  rw [mul_adjugate, hA, one_smul]

theorem Cond.stable {F : Fam R} {A B g : Mat n ℤ} (hA : Unimod A) (hg : act g A = A)
    (h : Cond F A B) : Cond F A (act g B) := by
  obtain ⟨M, hM, rfl, hL⟩ := h
  set k := A.adjugate * g * A
  have hkg : k * gᵀ = 1 := by
    simp only [k, mul_assoc]; rw [← mul_assoc g, show g * A * gᵀ = A from hg, adj_mul_self hA.2]
  have hgk : gᵀ * k = 1 := mul_eq_one_comm.1 hkg
  have hkA : kᵀ * A * k = A := by
    rw [mul_assoc, show A * k = g * A by simp only [k, ← mul_assoc, self_mul_adj hA.2, one_mul],
      ← mul_assoc, show kᵀ * g = (gᵀ * k)ᵀ by simp, hgk]; simp
  have hM' : (g * M * gᵀ).IsSymm := by
    simpa using Pencil.isSymm_congr hM gᵀ
  refine ⟨g * M * gᵀ, hM', ?_, fun p hp => ?_⟩
  · rw [act, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← act, hg]
  · have e : A.adjugate * (g * M * gᵀ) = k * (A.adjugate * M) * gᵀ := by
      simp only [k, mul_assoc]; rw [← mul_assoc A, self_mul_adj hA.2, one_mul]
    have := (hL p hp).conj (h := castM (ZMod p) k) (k := castM (ZMod p) gᵀ)
      (by rw [← castM_mul, hkg, castM_one]) (by rw [← castM_mul, hgk, castM_one])
      (by rw [← castM_transpose, ← castM_mul, ← castM_mul, hkA])
    unfold Loc; rwa [e, castM_mul, castM_mul]

/-- The condition in coordinates. -/
def Sel (F : Fam R) (A : Mat n ℤ) (c : SymIdx n → ℤ) : Prop :=
  D1 (F.N * rad F.N) c ∧ Cond F A (sm c)

theorem per_Sel (F : Fam R) {A : Mat n ℤ} (hA : A.IsSymm) : Per (F.N * rad F.N) (Sel F A) :=
  fun c c' h hc => ⟨per_D1 _ c c' h hc.1, hc.2.congr hA (sm_isSymm _) (cg_iff_dvd.1 h.symm)⟩

/-- The set `Φ A` of residues. -/
noncomputable def Phi (F : Fam R) (A : Mat n ℤ) : Finset (Mat n (ZMod (F.N * rad F.N))) :=
  (sel (F.N * rad F.N) (Sel F A)).image fun c => castM _ (sm c)

theorem unimod_of_mem_Phi {F : Fam R} {A : Mat n ℤ} {B : Mat n (ZMod (F.N * rad F.N))}
    (h : B ∈ Phi F A) : Unimod B := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 h
  exact ⟨isSymm_castM _ (sm_isSymm _), d1_iff.1 (mem_sel.1 hc).2.1⟩

theorem mem_Phi {F : Fam R} {A B : Mat n ℤ} (hA : A.IsSymm) (hB : Unimod B) (h : Cond F A B) :
    castM _ B ∈ Phi F A := by
  refine mem_image.2 ⟨_, red_mem_sel (c := co B) (q_pos F) (per_Sel F hA) ?_, ?_⟩
  · simp [Sel, D1, sm_co hB.1, hB.2, h]
  · rw [castM_eq (cg_red _ _), sm_co hB.1]

theorem stable_Phi {F : Fam R} {A g B : Mat n ℤ} (hA : Unimod A) (hg : act g A = A)
    (hB : Unimod B) (h : castM _ B ∈ Phi F A) : castM _ (act g B) ∈ Phi F A := by
  obtain ⟨c, hc, e⟩ := mem_image.1 h
  have hc' := (mem_sel.1 hc).2.2.congr hA.1 hB.1 (castM_eq_iff.1 e.symm)
  refine mem_Phi hA.1 ⟨by simpa [act] using Pencil.isSymm_congr hB.1 gᵀ, ?_⟩ (hc'.stable hA hg)
  have := congrArg det hg
  simp only [act, det_mul, det_transpose, hA.2, hB.2] at this ⊢
  exact this

/-! ### Counting -/

theorem cnt_Sel_le (F : Fam R) (A : Mat n ℤ) :
    cnt (F.N * rad F.N) (Sel F A) ≤ ∏ p ∈ F.N.primeFactors, cnt p fun c => Loc F A p (sm c) := by
  have hper : ∀ p, Per p fun c => Loc F A p (sm c) := fun p c c' h hc => hc.congr (castM_eq h)
  rw [← cnt_prod _ (fun p hp => Nat.prime_of_mem_primeFactors hp) _ fun p _ => hper p]
  choose! M hM hB hL using fun (c : SymIdx n → ℤ) (h : Sel F A c) => h.2
  refine cnt_le_of_inj (rad_pos _) (fun c c' h hc p hp => hper p c c' (h.of_dvd (dvd_rad hp))
    (hc p hp)) (fun c => co (M c)) (fun c hc p hp => by rw [sm_co (hM c hc)]; exact hL c hc p hp)
    fun c c' hc hc' h e => ?_
  have e1 := congrFun (congrArg co (hB c hc)) e
  have e2 := congrFun (congrArg co (hB c' hc')) e
  rw [co_sm] at e1 e2
  rw [e1, e2]
  obtain ⟨t, ht⟩ := h e
  refine ⟨t, ?_⟩
  change A e.1.1 e.1.2 + F.N * co (M c) e - (A e.1.1 e.1.2 + F.N * co (M c') e) = _
  unfold rad; rw [Nat.cast_mul]
  linear_combination (F.N : ℤ) * ht

theorem dim_eq (n : ℕ) : Fintype.card (SymIdx n) - 1 = pairs n + n - 1 := by
  rw [card_idx, pairs, Nat.choose_two_right, Nat.add_sub_cancel]
  rcases n with _ | n
  · rfl
  · rw [Nat.add_sub_cancel, show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]

theorem cnt_D1_ge (hn : Odd n) (F : Fam R) :
    F.N ^ (pairs n + n - 1) * ∏ p ∈ F.N.primeFactors, cnt p (D1 (n := n) p) ≤
      cnt (F.N * rad F.N) (D1 (n := n) (F.N * rad F.N)) := by
  rw [← cnt_prod _ (fun p hp => Nat.prime_of_mem_primeFactors hp) _ fun p _ => per_D1 p,
    ← dim_eq, mul_comm F.N]
  refine le_trans (Nat.mul_le_mul_left _ (le_of_eq (cnt_congr fun c => ?_)))
    (cnt_D1_lift hn (rad_pos _) F.N (N_pos F) fun p hp h =>
      dvd_rad (Nat.mem_primeFactors.2 ⟨hp, h, F.fits.1⟩))
  simp only [D1, Int.natCast_dvd]
  exact ⟨fun h => Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h,
    fun h p hp => (dvd_rad hp).trans h⟩

/-- Transfer a count from coordinates to matrices modulo `p`. -/
theorem exists_image {p : ℕ} [NeZero p] (P : Mat n ℤ → Prop) (Q : Mat n (ZMod p) → Prop)
    (hQ : ∀ c, P (sm c) → Q (castM (ZMod p) (sm c))) (φ : Mat n (ZMod p) → Mat n (ZMod p))
    (ψ : Mat n (ZMod p) → Mat n (ZMod p)) (hψ : ∀ X, ψ (φ X) = X) :
    ∃ S : Finset (Mat n (ZMod p)), S.card = cnt p (fun c => P (sm c)) ∧
      ∀ U ∈ S, ∃ X, Q X ∧ U = φ X := by
  refine ⟨(sel p fun c => P (sm c)).image fun c => φ (castM (ZMod p) (sm c)),
    card_image_of_injOn fun c hc c' hc' e => ?_, fun U hU => ?_⟩
  · have := congrArg ψ e
    simp only [hψ] at this
    exact eq_of_cg (mem_sel.1 hc).1 (mem_sel.1 hc').1 (cg_iff_dvd.2 (castM_eq_iff.1 this))
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hU
    exact ⟨_, hQ c (mem_sel.1 hc).2, rfl⟩

theorem le_cnt_D1 {p : ℕ} [NeZero p] (V : Finset (Mat n (ZMod p))) (hV : ∀ B ∈ V, Unimod B) :
    V.card ≤ cnt p (D1 (n := n) p) := by
  rw [← natCard_unimod, ← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun B => ⟨B.1, hV _ B.2⟩) fun a b e =>
    Subtype.ext (congrArg (fun x : {B // Unimod B} => x.1) e)

/-- The weight of a prime. -/
def wt (R : Req n) (p : ℕ) : ℕ := if p ∈ R.Qv then 2 else 1

/-- The slack allowed at a prime. -/
def slack (n p : ℕ) : ℕ := if p = 2 then 2 ^ (Fintype.card (SymIdx n) + (n - 1)) else 1

theorem local_bound {r : ℕ} (hr : 2 ≤ r) {R : Req (2 * r + 1)} (F : Fam R)
    {A : Mat (2 * r + 1) ℤ} (hA : Unimod A) {p : ℕ} (hp : p ∈ F.N.primeFactors) :
    wt R p * (cnt p fun c => Loc F A p (sm c)) * p ^ (2 * r) ≤
      slack (2 * r + 1) p * cnt p (D1 (n := 2 * r + 1) p) := by
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  by_cases h2 : p = 2
  · subst h2
    have hQ : 2 ∉ R.Qv := fun h => by have := (R.adm 2 h).2.1; omega
    have hpos : 0 < cnt 2 (D1 (n := 2 * r + 1) 2) :=
      cnt_pos two_pos (per_D1 2) (c := co A) (by simp [D1, sm_co hA.1, hA.2])
    simp only [wt, hQ, ite_false, one_mul, slack, ite_true, Nat.add_sub_cancel, pow_add]
    exact (Nat.mul_le_mul_right _ (cnt_le _ _)).trans (Nat.le_mul_of_pos_right _ hpos)
  simp only [slack, h2, ite_false, one_mul]
  have hA' := unimod_castM (ZMod p) hA
  have h1 : (castM (ZMod p) A).adjugate * castM (ZMod p) A = 1 := by
    rw [adjugate_mul, hA'.2, one_smul]
  have h1' : castM (ZMod p) A * (castM (ZMod p) A).adjugate = 1 := mul_eq_one_comm.1 h1
  obtain ⟨S, hS, hSQ⟩ := exists_image (p := p) (Loc F A p)
    (fun X => Good F p (castM (ZMod p) A) ((castM (ZMod p) A).adjugate * X))
    (fun c hc => by rwa [Loc, castM_mul, ← adj_castM] at hc)
    (fun X => (castM (ZMod p) A).adjugate * X) (fun X => castM (ZMod p) A * X)
    (fun X => by simp only [← mul_assoc, h1', one_mul])
  rw [← hS]
  let V := univ.filter fun B : Mat (2 * r + 1) (ZMod p) => Unimod B
  refine le_trans (Nat.mul_le_mul_right _ ?_) ((so_mul_le_card h2 hA'.1 hA'.2 V
    fun B hB hd => mem_filter.2 ⟨mem_univ _, hB, hd⟩).trans
    (le_cnt_D1 V fun B hB => (mem_filter.1 hB).2))
  by_cases hQ : p ∈ R.Qv
  · obtain ⟨ρ, hρ⟩ := F.split p hQ
    rw [wt, ite_eq_left hQ]
    refine card_goodSplit_le h2 (by omega) (ρ := ρ) hρ hA'.1 hA'.2 S fun U hU => ?_
    obtain ⟨X, hX, rfl⟩ := hSQ U hU
    rwa [Good, ite_eq_left hQ] at hX
  · rw [wt, ite_eq_right hQ, one_mul]
    have hG : ∀ U ∈ S, (castP (ZMod p) (F.res p)).Monic ∧
        (castP (ZMod p) (F.res p)).natDegree = 2 * r + 1 ∧
        GoodIrr (castP (ZMod p) (F.res p)) (castM (ZMod p) A) U := fun U hU => by
      obtain ⟨X, hX, rfl⟩ := hSQ U hU
      rwa [Good, ite_eq_right hQ] at hX
    rcases S.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · simp
    · exact card_goodIrr_le h2 (hG U hU).1 (hG U hU).2.1 (F.inert p hp hQ) hA'.1 hA'.2 S
        fun U hU => (hG U hU).2.2

theorem prod_wt (F : Fam R) : ∏ p ∈ F.N.primeFactors, wt R p = 2 ^ R.Qv.card := by
  simp only [wt]
  rw [← prod_filter, prod_const, filter_mem_eq_inter,
    inter_eq_right.2 fun v hv => mem_of_mem_Qv F hv]

theorem prod_slack_le (F : Fam R) : ∏ p ∈ F.N.primeFactors, slack n p ≤ slack n 2 := by
  simp only [slack, prod_ite_eq', ite_true]
  split_ifs
  · exact le_rfl
  · exact Nat.one_le_two_pow

theorem arith {w x x' y z k s s' d : ℕ} (hx : x ≤ x') (h : w * x' * y ≤ s * z)
    (hs : s ≤ s') (hz : k * z ≤ d) : w * x * (k * y) ≤ s' * d :=
  calc w * x * (k * y) = w * x * y * k := by ring
    _ ≤ w * x' * y * k := by gcongr
    _ ≤ s * z * k := by gcongr
    _ = s * (k * z) := by ring
    _ ≤ s' * d := by gcongr

theorem cnt_bound {r : ℕ} (hr : 2 ≤ r) {R : Req (2 * r + 1)} (F : Fam R)
    {A : Mat (2 * r + 1) ℤ} (hA : Unimod A) :
    2 ^ R.Qv.card * cnt (F.N * rad F.N) (Sel F A) * (F.N ^ (pairs (2 * r + 1) + (2 * r + 1) - 1) *
      rad F.N ^ (2 * r)) ≤ slack (2 * r + 1) 2 * cnt (F.N * rad F.N) (D1 (n := 2 * r + 1) (F.N * rad F.N)) := by
  have h := prod_le_prod fun p hp => local_bound hr F hA hp
  simp only [prod_mul_distrib, prod_pow, prod_wt] at h
  exact arith (cnt_Sel_le F A) h (prod_slack_le F) (cnt_D1_ge ⟨r, rfl⟩ F)

theorem real_arith {w x k y s d x' : ℕ} (hw : 0 < w) (hk : 0 < k) (hy : 0 < y) (hd : 0 < d)
    (hx : x' ≤ x) (h : w * x * (k * y) ≤ s * d) :
    (x' : ℝ) / d ≤ s * (1 / w) * (1 / (k * y)) := by
  have h' : ((w * x' * (k * y) : ℕ) : ℝ) ≤ (s * d : ℕ) := by
    exact_mod_cast le_trans (by gcongr) h
  push_cast at h'
  have : (0 : ℝ) < w := by exact_mod_cast hw
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < y := by exact_mod_cast hy
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith

/-- The density of `Φ A` is halved for each prime of `Qv`. -/
theorem dens_Phi_le {r : ℕ} (hr : 2 ≤ r) {R : Req (2 * r + 1)} (F : Fam R)
    {A : Mat (2 * r + 1) ℤ} (hA : Unimod A) :
    Inputs.dens (Phi F A) ≤ slack (2 * r + 1) 2 * (1 / 2 : ℝ) ^ R.Qv.card * F.vol := by
  have : NeZero (F.N * rad F.N) := ⟨(q_pos F).ne'⟩
  have hpos : 0 < cnt (F.N * rad F.N) (D1 (n := 2 * r + 1) (F.N * rad F.N)) :=
    cnt_pos (q_pos F) (per_D1 _) (c := co A) (by simp [D1, sm_co hA.1, hA.2])
  have h := real_arith (x' := (Phi F A).card) (by positivity) (pow_pos (N_pos F) _)
    (pow_pos (rad_pos _) _) hpos card_image_le (cnt_bound hr F hA)
  unfold Inputs.dens
  rw [natCard_unimod, Fam.vol, Nat.add_sub_cancel, div_pow, one_pow]
  push_cast at h
  exact h

end LayerPart.Density
