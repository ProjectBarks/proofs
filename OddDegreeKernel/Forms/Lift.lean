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

public import OddDegreeKernel.Inputs
public import TauCeti.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import all TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import all TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import all TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Counting symmetric matrices of determinant one modulo `m`

Residues modulo `m` of symmetric integral matrices are counted through their coordinates in
`[0, m)`. The count is multiplicative in coprime moduli, and each class of determinant one
modulo `m` has at least `p^d` lifts modulo `m p` when `p ∣ m` is prime, `d = n(n+1)/2 - 1`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Lift

open Matrix Finset Inputs

attribute [local instance] Classical.propDecidable

/-! ### Counting residues of integer vectors -/

section Box
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Representatives of residues modulo `m`. -/
def box (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Ico 0 (m : ℤ)

def red (m : ℕ) (c : ι → ℤ) : ι → ℤ := fun i => c i % m

/-- Congruence modulo `m`. -/
def Cg (m : ℕ) (c c' : ι → ℤ) : Prop := ∀ i, (m : ℤ) ∣ c i - c' i

/-- `P` depends only on the residue modulo `m`. -/
def Per (m : ℕ) (P : (ι → ℤ) → Prop) : Prop := ∀ c c', Cg m c c' → P c → P c'

noncomputable def sel (m : ℕ) (P : (ι → ℤ) → Prop) : Finset (ι → ℤ) := (box ι m).filter P

noncomputable def cnt (m : ℕ) (P : (ι → ℤ) → Prop) : ℕ := (sel m P).card

theorem mem_box {m : ℕ} {c : ι → ℤ} : c ∈ box ι m ↔ ∀ i, 0 ≤ c i ∧ c i < m := by simp [box]

theorem mem_sel {m : ℕ} {P : (ι → ℤ) → Prop} {c : ι → ℤ} : c ∈ sel m P ↔ c ∈ box ι m ∧ P c :=
  mem_filter

theorem red_mem {m : ℕ} (hm : 0 < m) (c : ι → ℤ) : red m c ∈ box ι m :=
  mem_box.2 fun i => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem cg_red (m : ℕ) (c : ι → ℤ) : Cg m (red m c) c := fun i => Int.dvd_emod_sub_self

theorem Cg.symm {m : ℕ} {c c' : ι → ℤ} (h : Cg m c c') : Cg m c' c := fun i =>
  dvd_sub_comm.1 (h i)

theorem Cg.trans {m : ℕ} {c c' c'' : ι → ℤ} (h : Cg m c c') (h' : Cg m c' c'') : Cg m c c'' :=
  fun i => by simpa using dvd_add (h i) (h' i)

theorem Cg.of_dvd {m k : ℕ} {c c' : ι → ℤ} (h : Cg m c c') (hk : k ∣ m) : Cg k c c' :=
  fun i => (Int.natCast_dvd_natCast.2 hk).trans (h i)

theorem red_eq {m : ℕ} {c c' : ι → ℤ} (h : Cg m c c') : red m c = red m c' :=
  funext fun i => Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (h i))

theorem eq_of_cg {m : ℕ} {c c' : ι → ℤ} (hc : c ∈ box ι m) (hc' : c' ∈ box ι m)
    (h : Cg m c c') : c = c' := by
  funext i
  have := congrFun (red_eq h) i
  simp only [red] at this
  rwa [Int.emod_eq_of_lt (mem_box.1 hc i).1 (mem_box.1 hc i).2,
    Int.emod_eq_of_lt (mem_box.1 hc' i).1 (mem_box.1 hc' i).2] at this

theorem red_mem_sel {m : ℕ} {P : (ι → ℤ) → Prop} (hm : 0 < m) (hP : Per m P) {c : ι → ℤ}
    (h : P c) : red m c ∈ sel m P := mem_sel.2 ⟨red_mem hm c, hP _ _ (cg_red m c).symm h⟩

theorem cg_of_red_eq {m : ℕ} {c c' : ι → ℤ} (h : red m c = red m c') : Cg m c c' :=
  (cg_red m c).symm.trans (h ▸ cg_red m c')

theorem card_box (m : ℕ) : (box ι m).card = m ^ Fintype.card ι := by simp [box]

theorem cnt_le (m : ℕ) (P : (ι → ℤ) → Prop) : cnt m P ≤ m ^ Fintype.card ι :=
  (card_filter_le _ _).trans (card_box m).le

theorem cnt_mono {m : ℕ} {P Q : (ι → ℤ) → Prop} (h : ∀ c, P c → Q c) : cnt m P ≤ cnt m Q :=
  card_le_card fun c hc => mem_sel.2 ⟨(mem_sel.1 hc).1, h c (mem_sel.1 hc).2⟩

theorem cnt_congr {m : ℕ} {P Q : (ι → ℤ) → Prop} (h : ∀ c, P c ↔ Q c) : cnt m P = cnt m Q :=
  le_antisymm (cnt_mono fun c => (h c).1) (cnt_mono fun c => (h c).2)

theorem cnt_pos {m : ℕ} {P : (ι → ℤ) → Prop} (hm : 0 < m) (hP : Per m P) {c : ι → ℤ}
    (h : P c) : 0 < cnt m P := card_pos.2 ⟨_, red_mem_sel hm hP h⟩

/-- An injection on residue classes compares counts. -/
theorem cnt_le_of_inj {m k : ℕ} {P Q : (ι → ℤ) → Prop} (hk : 0 < k) (hQ : Per k Q)
    (f : (ι → ℤ) → ι → ℤ) (hf : ∀ c, P c → Q (f c))
    (hinj : ∀ c c', P c → P c' → Cg k (f c) (f c') → Cg m c c') : cnt m P ≤ cnt k Q :=
  card_le_card_of_injOn (fun c => red k (f c))
    (fun c hc => red_mem_sel hk hQ (hf c (mem_sel.1 hc).2))
    fun c hc c' hc' e => eq_of_cg (mem_sel.1 hc).1 (mem_sel.1 hc').1
      (hinj _ _ (mem_sel.1 hc).2 (mem_sel.1 hc').2 (cg_of_red_eq e))

theorem cg_mul {a b : ℕ} (hab : a.Coprime b) {c c' : ι → ℤ} (ha : Cg a c c') (hb : Cg b c c') :
    Cg (a * b) c c' := fun i => by
  push_cast; exact (Nat.isCoprime_iff_coprime.2 hab).mul_dvd (ha i) (hb i)

/-- The Chinese remainder theorem for counts. -/
theorem cnt_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {P Q : (ι → ℤ) → Prop} (hP : Per a P) (hQ : Per b Q) :
    cnt (a * b) (fun c => P c ∧ Q c) = cnt a P * cnt b Q := by
  let f := fun c : ι → ℤ => (red a c, red b c)
  have hinj : Set.InjOn f (box ι (a * b)) := fun c hc c' hc' e =>
    eq_of_cg hc hc' (cg_mul hab (cg_of_red_eq (congrArg Prod.fst e))
      (cg_of_red_eq (congrArg Prod.snd e)))
  have himg : (box ι (a * b)).image f = box ι a ×ˢ box ι b := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨c, -, rfl⟩ := mem_image.1 hx
      exact mem_product.2 ⟨red_mem ha c, red_mem hb c⟩
    · rw [card_image_of_injOn hinj, card_product, card_box, card_box, card_box, mul_pow]
  have hsub : sel (a * b) (fun c => P c ∧ Q c) ⊆ box ι (a * b) := fun c hc => (mem_sel.1 hc).1
  unfold cnt
  rw [← card_product, ← card_image_of_injOn (hinj.mono (coe_subset.2 hsub))]
  congr 1
  ext x
  simp only [mem_image, mem_product, mem_sel]
  constructor
  · rintro ⟨c, ⟨-, h1, h2⟩, rfl⟩
    exact ⟨mem_sel.1 (red_mem_sel ha hP h1), mem_sel.1 (red_mem_sel hb hQ h2)⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (himg ▸ mem_product.2 ⟨h1, h3⟩ :
      x ∈ (box ι (a * b)).image f)
    exact ⟨c, ⟨hc, hP _ _ (cg_red a c) h2, hQ _ _ (cg_red b c) h4⟩, rfl⟩

theorem cnt_one {P : (ι → ℤ) → Prop} (h : ∀ c, P c) : cnt 1 P = 1 := by
  rw [cnt_congr (Q := fun _ => True) fun c => iff_true_intro (h c)]
  simp [cnt, sel, card_box]

/-- Multiplicativity over a finite set of distinct primes. -/
theorem cnt_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (P : ℕ → (ι → ℤ) → Prop)
    (hP : ∀ p ∈ S, Per p (P p)) :
    cnt (∏ p ∈ S, p) (fun c => ∀ p ∈ S, P p c) = ∏ p ∈ S, cnt p (P p) := by
  induction S using Finset.induction_on with
  | empty => simpa using cnt_one (ι := ι) (P := fun _ => True) fun _ => trivial
  | insert a S ha ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hP' : ∀ p ∈ S, Per p (P p) := fun p hp => hP p (mem_insert_of_mem hp)
    have hpa := hS a (mem_insert_self _ _)
    rw [prod_insert ha, prod_insert ha, ← ih hS' hP',
      ← cnt_mul hpa.pos (prod_pos fun p hp => (hS' p hp).pos)
        (Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hpa (hS' p hp)).2 fun e => ha (e ▸ hp))
        (hP a (mem_insert_self _ _))
        (fun c c' h hc p hp => hP' p hp c c' (h.of_dvd (dvd_prod_of_mem _ hp)) (hc p hp))]
    exact cnt_congr fun c => by simp

end Box

/-! ### Symmetric matrices in coordinates -/

variable {n : ℕ}

/-- The symmetric matrix with coordinates `c`. -/
def sm (c : SymIdx n → ℤ) : Mat n ℤ := of fun i j =>
  if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩

def co (X : Mat n ℤ) : SymIdx n → ℤ := fun e => X e.1.1 e.1.2

@[simp] theorem co_sm (c : SymIdx n → ℤ) : co (sm c) = c := by
  ext ⟨⟨i, j⟩, h⟩; simp [co, sm, h]

theorem sm_isSymm (c : SymIdx n → ℤ) : (sm c).IsSymm := by
  ext i j
  simp only [sm, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_total i j) (by tauto)

@[simp] theorem sm_co {X : Mat n ℤ} (hX : X.IsSymm) : sm (co X) = X := by
  ext i j; simp only [sm, co, of_apply]; split_ifs
  · rfl
  · exact hX.apply i j

theorem sm_add (c c' : SymIdx n → ℤ) : sm (c + c') = sm c + sm c' := by
  ext i j; simp only [sm, of_apply, Matrix.add_apply]; split_ifs <;> rfl

theorem sm_sub (c c' : SymIdx n → ℤ) : sm (c - c') = sm c - sm c' := by
  ext i j; simp only [sm, of_apply, Matrix.sub_apply]; split_ifs <;> rfl

theorem sm_smul (a : ℤ) (c : SymIdx n → ℤ) : sm (a • c) = a • sm c := by
  ext i j; simp only [sm, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem cg_iff_dvd {m : ℕ} {c c' : SymIdx n → ℤ} :
    Cg m c c' ↔ ∀ i j, (m : ℤ) ∣ sm c i j - sm c' i j := by
  refine ⟨fun h i j => ?_, fun h e => by simpa [sm, e.2] using h e.1.1 e.1.2⟩
  simp only [sm, of_apply]; split_ifs <;> exact h _

theorem cg_co {m : ℕ} {X Y : Mat n ℤ} (h : ∀ i j, (m : ℤ) ∣ X i j - Y i j) :
    Cg m (co X) (co Y) := fun e => h _ _

theorem castM_eq_iff {m : ℕ} {X Y : Mat n ℤ} :
    castM (ZMod m) X = castM (ZMod m) Y ↔ ∀ i j, (m : ℤ) ∣ X i j - Y i j := by
  rw [← Matrix.ext_iff]
  simp only [castM, map_apply, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact forall₂_congr fun i j => dvd_sub_comm

theorem castM_eq {m : ℕ} {c c' : SymIdx n → ℤ} (h : Cg m c c') :
    castM (ZMod m) (sm c) = castM (ZMod m) (sm c') := castM_eq_iff.2 (cg_iff_dvd.1 h)

theorem det_castM (R : Type) [CommRing R] (X : Mat n ℤ) : (castM R X).det = X.det :=
  ((Int.castRingHom R).map_det X).symm

theorem adj_castM (R : Type) [CommRing R] (X : Mat n ℤ) :
    (castM R X).adjugate = castM R X.adjugate := ((Int.castRingHom R).map_adjugate X).symm

theorem castM_mul (R : Type) [CommRing R] (X Y : Mat n ℤ) :
    castM R (X * Y) = castM R X * castM R Y := Matrix.map_mul

theorem castM_one (R : Type) [CommRing R] : castM R (1 : Mat n ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem castM_add (R : Type) [CommRing R] (X Y : Mat n ℤ) :
    castM R (X + Y) = castM R X + castM R Y := Matrix.map_add _ (map_add _) _ _

theorem castM_smul (R : Type) [CommRing R] (a : ℤ) (X : Mat n ℤ) :
    castM R (a • X) = (a : R) • castM R X := by
  ext i j; exact Int.cast_mul a (X i j)

theorem castM_transpose (R : Type) [CommRing R] (X : Mat n ℤ) :
    castM R Xᵀ = (castM R X)ᵀ := rfl

theorem isSymm_castM (R : Type) [CommRing R] {X : Mat n ℤ} (h : X.IsSymm) :
    (castM R X).IsSymm := h.map _

theorem unimod_castM (R : Type) [CommRing R] {X : Mat n ℤ} (h : Unimod X) :
    Unimod (castM R X) := ⟨isSymm_castM R h.1, by rw [det_castM, h.2]; simp⟩

theorem cg_det {m : ℕ} {c c' : SymIdx n → ℤ} (h : Cg m c c') :
    (m : ℤ) ∣ (sm c).det - (sm c').det := by
  have := congrArg det (castM_eq h)
  rw [det_castM, det_castM, ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  exact dvd_sub_comm.1 this

/-- Determinant one modulo `m`. -/
def D1 (m : ℕ) (c : SymIdx n → ℤ) : Prop := (m : ℤ) ∣ (sm c).det - 1

theorem per_D1 (m : ℕ) : Per m (D1 (n := n) m) := fun c c' h hc => by
  simpa [D1] using dvd_sub hc (cg_det h)

theorem d1_iff {m : ℕ} {c : SymIdx n → ℤ} : D1 m c ↔ (castM (ZMod m) (sm c)).det = 1 := by
  rw [det_castM, D1, dvd_sub_comm, ← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp

/-- The number of symmetric matrices of determinant one modulo `m`. -/
theorem natCard_unimod (m : ℕ) [NeZero m] :
    Nat.card {B : Mat n (ZMod m) // Unimod B} = cnt m (D1 (n := n) m) := by
  rw [cnt, ← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective (fun c => ⟨castM (ZMod m) (sm c.1),
    isSymm_castM _ (sm_isSymm _), d1_iff.1 (mem_sel.1 c.2).2⟩) ⟨fun c c' e => ?_, ?_⟩
  · exact Subtype.ext (eq_of_cg (mem_sel.1 c.2).1 (mem_sel.1 c'.2).1
      (cg_iff_dvd.2 (castM_eq_iff.1 (congrArg Subtype.val e))))
  · rintro ⟨B, hB, hd⟩
    let X : Mat n ℤ := B.map fun x => (x.val : ℤ)
    have hX : castM (ZMod m) X = B := by ext i j; simp [castM, X]
    have hXs : sm (co X) = X := sm_co (hB.map _)
    have h1 : D1 m (co X) := by rw [d1_iff, hXs, hX, hd]
    refine ⟨⟨_, red_mem_sel (NeZero.pos m) (per_D1 m) h1⟩, Subtype.ext ?_⟩
    simp only; rw [castM_eq (cg_red m _), hXs, hX]

theorem card_idx (n : ℕ) : Fintype.card (SymIdx n) = (n + 1).choose 2 := by
  have h := natCard_isSymm (Fin n) (ZMod 2)
  rw [Nat.card_zmod, Fintype.card_fin] at h
  apply Nat.pow_right_injective le_rfl
  simp only
  rw [← h, ← card_box, ← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun c => ⟨castM (ZMod 2) (sm c.1),
    isSymm_castM _ (sm_isSymm _)⟩) ⟨fun c c' e => ?_, ?_⟩
  · exact Subtype.ext (eq_of_cg c.2 c'.2 (cg_iff_dvd.2 (castM_eq_iff.1 (congrArg Subtype.val e))))
  · rintro ⟨B, hB⟩
    let X : Mat n ℤ := B.map fun x => (x.val : ℤ)
    have hX : castM (ZMod 2) X = B := by ext i j; simp [castM, X]
    refine ⟨⟨_, red_mem two_pos (co X)⟩, Subtype.ext ?_⟩
    simp only; rw [castM_eq (cg_red 2 _), sm_co (hB.map _), hX]

/-! ### Lifting -/

theorem det_add_vv {K : Type} [CommRing K] {Y : Mat n K} (hY : Y.det = 1) (v : Fin n → K) :
    (Y + vecMulVec v v).det = 1 + v ⬝ᵥ Y.adjugate *ᵥ v := by
  have h1 : Y.adjugate * Y = 1 := by rw [adjugate_mul, hY, one_smul]
  have h2 : Y.adjugate.det = 1 := by simpa [hY] using congrArg det h1
  rw [← one_mul (det _), ← h2, ← det_mul, mul_add, h1, mul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, h2]

/-- A symmetric matrix of determinant one in odd dimension has a nonisotropic vector with a
coordinate equal to one. -/
theorem exists_aniso {p : ℕ} [hp : Fact p.Prime] (hn : Odd n) {Y : Mat n (ZMod p)}
    (hY : Unimod Y) : ∃ (v : Fin n → ZMod p) (i : Fin n), v i = 1 ∧
      v ⬝ᵥ Y.adjugate *ᵥ v ≠ 0 := by
  have hH := hY.1.adjugate
  have h1 : Y * Y.adjugate = 1 := by rw [mul_adjugate, hY.2, one_smul]
  have hval : ∀ i j, Pi.single i 1 ⬝ᵥ Y.adjugate *ᵥ Pi.single j 1 = Y.adjugate i j := by
    simp
  by_cases hd : ∃ i, Y.adjugate i i ≠ 0
  · obtain ⟨i, hi⟩ := hd
    exact ⟨Pi.single i 1, i, by simp, by rwa [hval]⟩
  push Not at hd
  by_cases h2 : (2 : ZMod p) = 0
  · exfalso
    have := hY.1.two_dvd_trace_mul hH fun i => by rw [hd]; exact dvd_zero _
    rw [h1, trace_one, Fintype.card_fin, h2, zero_dvd_iff] at this
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2))
    subst hp2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 this)
  · have : ∃ i j, Y.adjugate i j ≠ 0 := by
      by_contra hcon; push Not at hcon
      have : Y.adjugate = 0 := Matrix.ext hcon
      have h3 := congrArg det h1
      have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
      rw [‹Y.adjugate = 0›] at h3; simp at h3
    obtain ⟨i, j, hij⟩ := this
    have hne : i ≠ j := fun e => hij (e ▸ hd j)
    refine ⟨Pi.single i 1 + Pi.single j 1, i, by simp [hne], ?_⟩
    rw [hH.add_dotProduct_mulVec_add, hval, hval, hval, hd, hd]
    simpa using ⟨h2, hij⟩

/-- One lifting step: at least `p ^ (|ι| - 1)` lifts of each class. -/
theorem exists_lifts {p m : ℕ} [hp : Fact p.Prime] (hn : Odd n) (hm : 0 < m) (hpm : p ∣ m)
    {c : SymIdx n → ℤ} (hc : D1 m c) :
    ∃ T : Finset (SymIdx n → ℤ), p ^ (Fintype.card (SymIdx n) - 1) ≤ T.card ∧
      ∀ z ∈ T, z ∈ box _ (m * p) ∧ D1 (m * p) z ∧ Cg m z c := by
  have hpm' : (p : ℤ) ∣ m := Int.natCast_dvd_natCast.2 hpm
  have hdet : ∀ c', Cg m c' c → (castM (ZMod p) (sm c')).det = 1 := fun c' h =>
    d1_iff.1 (hpm'.trans (per_D1 m c c' h.symm hc))
  obtain ⟨v, i0, hv0, hv⟩ := exists_aniso hn ⟨isSymm_castM _ (sm_isSymm c), hdet c fun _ => by simp⟩
  let w : Fin n → ℤ := fun i => if i = i0 then 1 else (v i).val
  have hw : (Int.castRingHom (ZMod p)) ∘ w = v := by
    ext i; simp only [w, Function.comp]; split_ifs with h
    · simp [h, hv0]
    · simp
  let e0 : SymIdx n := ⟨(i0, i0), le_rfl⟩
  let E : SymIdx n → ℤ := co (vecMulVec w w)
  have hEs : sm E = vecMulVec w w := sm_co (transpose_vecMulVec w w)
  have hE0 : E e0 = 1 := by simp [E, e0, co, w, vecMulVec]
  let F := {e : SymIdx n // e ≠ e0}
  let ext' : (F → ℤ) → SymIdx n → ℤ := fun f e => if h : e = e0 then 0 else f ⟨e, h⟩
  have hlift : ∀ f : F → ℤ, ∃ t : ℤ, D1 (m * p) (c + (m : ℤ) • (ext' f + t • E)) := by
    intro f
    let y := c + (m : ℤ) • ext' f
    have hy : Cg m y c := fun e => by simp [y]
    obtain ⟨a, ha⟩ := per_D1 m c y hy.symm hc
    set s := (sm y + vecMulVec w w).det - (sm y).det
    have hs : (s : ZMod p) ≠ 0 := by
      have hmap : castM (ZMod p) (vecMulVec w w) = vecMulVec v v := by
        rw [← hw]; ext i j; simp [castM, vecMulVec]
      have := det_add_vv (hdet y hy) v
      rw [← hmap, ← castM_add, det_castM, castM_eq (hy.of_dvd hpm)] at this
      have h1 := hdet y hy
      rw [det_castM] at h1
      simp only [s, Int.cast_sub, this, h1]; simpa using hv
    let t : ℤ := ((-(a : ZMod p) / s).val : ℤ)
    have ht : (p : ℤ) ∣ a + t * s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [t, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp; ring
    refine ⟨t, ?_⟩
    have : sm (c + (m : ℤ) • (ext' f + t • E)) = sm y + ((m : ℤ) * t) • vecMulVec w w := by
      simp only [y, sm_add, sm_smul, hEs, smul_add, smul_smul, add_assoc]
    rw [D1, this, det_add_smul_vecMulVec]
    obtain ⟨b, hb⟩ := ht
    refine ⟨b, ?_⟩
    push_cast
    change _ + _ * s - 1 = _
    linear_combination ha + (m : ℤ) * hb
  choose t ht using hlift
  let z := fun f : F → ℤ => c + (m : ℤ) • (ext' f + t f • E)
  have hmp : 0 < m * p := Nat.mul_pos hm hp.out.pos
  have hz : ∀ f, Cg m (z f) c := fun f e => by simp [z]
  refine ⟨(box F p).image fun f => red (m * p) (z f), ?_, fun x hx => ?_⟩
  · rw [card_image_of_injOn, card_box]
    · simp [F]
    intro f hf f' hf' heq
    refine eq_of_cg hf hf' fun ⟨e, he⟩ => ?_
    have key : ∀ e, (p : ℤ) ∣ (ext' f + t f • E) e - (ext' f' + t f' • E) e := fun e => by
      have := cg_of_red_eq heq e
      rw [show z f e - z f' e = m * ((ext' f + t f • E) e - (ext' f' + t f' • E) e) by
        simp [z]; ring] at this
      push_cast at this
      exact (mul_dvd_mul_iff_left (by omega)).1 this
    have h0 := key e0
    simp [ext', hE0] at h0
    have h1 := dvd_sub (key e) (h0.mul_right (E e))
    simp only [ext', he, dite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    convert h1 using 1; ring
  · obtain ⟨f, -, rfl⟩ := mem_image.1 hx
    exact ⟨red_mem hmp _, per_D1 _ _ _ (cg_red _ _).symm (ht f),
      ((cg_red _ _).of_dvd (dvd_mul_right m p)).trans (hz f)⟩

theorem cnt_D1_step {p m : ℕ} [Fact p.Prime] (hn : Odd n) (hm : 0 < m) (hpm : p ∣ m) :
    p ^ (Fintype.card (SymIdx n) - 1) * cnt m (D1 (n := n) m) ≤ cnt (m * p) (D1 (n := n) (m * p)) := by
  refine mul_card_image_le_card_of_maps_to (f := red m) (fun z hz => ?_) _ fun c hc => ?_
  · have := (mem_sel.1 hz).2
    exact red_mem_sel hm (per_D1 m) ((Int.natCast_dvd_natCast.2 (dvd_mul_right m p)).trans this)
  · obtain ⟨hcb, hc⟩ := mem_sel.1 hc
    obtain ⟨T, hT, hT'⟩ := exists_lifts hn hm hpm hc
    refine hT.trans (card_le_card fun z hz => ?_)
    obtain ⟨h1, h2, h3⟩ := hT' z hz
    exact mem_filter.2 ⟨mem_sel.2 ⟨h1, h2⟩,
      eq_of_cg (red_mem hm z) hcb ((cg_red m z).trans h3)⟩

/-- Lifting from modulus `m` to `m * k` when every prime of `k` divides `m`. -/
theorem cnt_D1_lift (hn : Odd n) {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 0 < k)
    (hkm : ∀ p, p.Prime → p ∣ k → p ∣ m) :
    k ^ (Fintype.card (SymIdx n) - 1) * cnt m (D1 (n := n) m) ≤
      cnt (m * k) (D1 (n := n) (m * k)) := by
  induction k using Nat.recOnMul generalizing m with
  | zero => omega
  | one => simp
  | prime p hp => have := Fact.mk hp; exact cnt_D1_step hn hm (hkm p hp dvd_rfl)
  | mul a b iha ihb =>
    have ha : 0 < a := Nat.pos_of_mul_pos_right hk
    have hb : 0 < b := Nat.pos_of_mul_pos_left hk
    have h1 := iha hm ha fun p hp h => hkm p hp (h.mul_right b)
    have h2 := ihb (Nat.mul_pos hm ha) hb fun p hp h => (hkm p hp (h.mul_left a)).mul_right a
    rw [← mul_assoc, mul_pow, mul_comm (a ^ _), mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans h2

end LayerPart.Lift
