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

public import FunctionFieldKernel.ClassNumber.Char
public import FunctionFieldKernel.Defs.Two

/-!
# Finiteness of the class set of right ideals of an order

Lattices are additive subgroups of a ring `D`. For an order `O` with a finite `k[X]`-basis,
every right `O`-ideal of finite index in `O` is a left translate of one of finitely many lattices.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore
open ClassNumber (low mem_low card_low)

open Finset

noncomputable section

section Lat

variable {D : Type} [Ring D]

/-- The left translate `g I`. -/
def lmul (g : D) (I : AddSubgroup D) : AddSubgroup D := I.map (AddMonoidHom.mulLeft g)

theorem mem_lmul {g x : D} {I : AddSubgroup D} : x ∈ lmul g I ↔ ∃ y ∈ I, g * y = x := Iff.rfl

theorem mul_mem_lmul {g y : D} {I : AddSubgroup D} (h : y ∈ I) : g * y ∈ lmul g I := ⟨y, h, rfl⟩

theorem lmul_le {g : D} {I J : AddSubgroup D} : lmul g I ≤ J ↔ ∀ y ∈ I, g * y ∈ J :=
  ⟨fun h _ hy => h ⟨_, hy, rfl⟩, fun h => by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩

theorem lmul_mono (g : D) {I J : AddSubgroup D} (h : I ≤ J) : lmul g I ≤ lmul g J :=
  AddSubgroup.map_mono h

theorem lmul_lmul (g h : D) (I : AddSubgroup D) : lmul g (lmul h I) = lmul (g * h) I := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, mul_assoc _ _ _⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨h * y, ⟨y, hy, rfl⟩, (mul_assoc _ _ _).symm⟩

theorem lmul_one (I : AddSubgroup D) : lmul 1 I = I := by
  ext x; simp [mem_lmul]

theorem lmul_inv_lmul (g : Dˣ) (I : AddSubgroup D) : lmul (↑g⁻¹ : D) (lmul g I) = I := by
  rw [lmul_lmul, Units.inv_mul, lmul_one]

theorem lmul_lmul_inv (g : Dˣ) (I : AddSubgroup D) : lmul (g : D) (lmul (↑g⁻¹ : D) I) = I := by
  rw [lmul_lmul, Units.mul_inv, lmul_one]

theorem lmul_le_lmul (g : Dˣ) {I J : AddSubgroup D} : lmul (g : D) I ≤ lmul (g : D) J ↔ I ≤ J :=
  ⟨fun h => by simpa [lmul_inv_lmul] using lmul_mono (↑g⁻¹ : D) h, lmul_mono _⟩

theorem eq_lmul_inv {g : Dˣ} {I J : AddSubgroup D} (h : lmul (g : D) I = J) :
    I = lmul (↑g⁻¹ : D) J := by rw [← h, lmul_inv_lmul]

/-- Only finitely many lattices lie between two lattices of finite relative index. -/
theorem finite_between {A B : AddSubgroup D} (h : A.relIndex B ≠ 0) :
    {I : AddSubgroup D | A ≤ I ∧ I ≤ B}.Finite := by
  have : Finite (B ⧸ A.addSubgroupOf B) := Nat.finite_of_card_ne_zero h
  refine Set.Finite.of_finite_image (f := fun I : AddSubgroup D =>
    ((↑) : B → B ⧸ A.addSubgroupOf B) '' {x : B | (x : D) ∈ I}) (Set.toFinite _) ?_
  have key : ∀ I J : AddSubgroup D, A ≤ J → I ≤ B →
      ((↑) : B → B ⧸ A.addSubgroupOf B) '' {x : B | (x : D) ∈ I} ⊆
        ((↑) : B → B ⧸ A.addSubgroupOf B) '' {x : B | (x : D) ∈ J} → I ≤ J := by
    intro I J hJ hI hsub x hx
    obtain ⟨y, hy, he⟩ := hsub ⟨⟨x, hI hx⟩, hx, rfl⟩
    have hd : -(y : D) + x ∈ A := (QuotientAddGroup.eq (s := A.addSubgroupOf B)).1 he
    simpa using J.add_mem hy (hJ hd)
  intro I hI J hJ he
  exact le_antisymm (key I J hJ.1 hI.2 he.le) (key J I hI.1 hJ.2 he.ge)

end Lat

/-! ### Counting in coordinates -/

section Coord

open Polynomial

/-- A bound on the size of separated finsets bounds the index. -/
theorem index_le_of_bound {G : Type} [AddCommGroup G] (A : AddSubgroup G) (K : ℕ)
    (h : ∀ S : Finset G, (∀ x ∈ S, ∀ y ∈ S, x - y ∈ A → x = y) → S.card ≤ K) :
    A.index ≠ 0 ∧ A.index ≤ K := by
  classical
  have hb : ∀ T : Finset (G ⧸ A), T.card ≤ K := by
    intro T
    rw [← card_image_of_injective T Quotient.out_injective]
    refine h _ fun x hx y hy hxy => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := mem_image.1 hy
    congr 1
    rw [← QuotientAddGroup.out_eq' a, ← QuotientAddGroup.out_eq' b, QuotientAddGroup.eq]
    rw [neg_add_eq_sub, ← neg_sub]; exact A.neg_mem hxy
  have hfin : Finite (G ⧸ A) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (G ⧸ A) (K + 1)
    have := hb T
    omega
  have := Fintype.ofFinite (G ⧸ A)
  refine ⟨AddSubgroup.index_ne_zero_of_finite, ?_⟩
  rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hb univ

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {n : ℕ}

/-- Vectors of polynomials of degree `< T`. -/
def box (k : Type) [Field k] [Fintype k] [DecidableEq k] (n T : ℕ) : Finset (Fin n → k[X]) :=
  Fintype.piFinset fun _ => low k T

theorem mem_box {T : ℕ} {c : Fin n → k[X]} : c ∈ box k n T ↔ ∀ i, (c i).degree < T := by
  simp [box, mem_low]

theorem card_box (T : ℕ) : (box k n T).card = (Fintype.card k ^ n) ^ T := by
  simp [box, card_low, ← pow_mul, mul_comm]

theorem deg_add_lt {f g : k[X]} {T : ℕ} (hf : f.degree < T) (hg : g.degree < T) :
    (f + g).degree < T := (degree_add_le _ _).trans_lt (max_lt hf hg)

theorem deg_sub_lt {f g : k[X]} {T : ℕ} (hf : f.degree < T) (hg : g.degree < T) :
    (f - g).degree < T := (degree_sub_le _ _).trans_lt (max_lt hf hg)

theorem deg_lt_of_le {f : k[X]} {T S : ℕ} (hf : f.natDegree ≤ S) (h : S < T) : f.degree < T :=
  degree_le_natDegree.trans_lt (by exact_mod_cast hf.trans_lt h)

theorem natDeg_le_of_lt {f : k[X]} {T : ℕ} (hf : f.degree < T) : f.natDegree ≤ T :=
  natDegree_le_of_degree_le hf.le

/-- An injective endomorphism of `k[X]ⁿ` that raises degrees by at most `R` has cokernel of
size at most `q^(nR)`. -/
theorem index_range_le (f : (Fin n → k[X]) →+ (Fin n → k[X])) (hf : Function.Injective f)
    (R : ℕ) (hR : ∀ T : ℕ, ∀ x ∈ box k n T, f x ∈ box k n (T + R)) :
    f.range.index ≠ 0 ∧ f.range.index ≤ (Fintype.card k ^ n) ^ R := by
  classical
  refine index_le_of_bound _ _ fun S hS => ?_
  set T : ℕ := (S.sup fun s => univ.sup fun i => (s i).natDegree) + 1
  have hT : ∀ s ∈ S, ∀ i, (s i).degree < ((T + R : ℕ) : WithBot ℕ) := fun s hs i => by
    have : (s i).natDegree ≤ S.sup fun s => univ.sup fun i => (s i).natDegree :=
      (le_sup (f := fun i => (s i).natDegree) (mem_univ i)).trans
        (le_sup (f := fun s : Fin n → k[X] => univ.sup fun i => (s i).natDegree) hs)
    exact deg_lt_of_le this (by omega)
  have hc : (S ×ˢ box k n T).card ≤ (box k n (T + R)).card := by
    refine card_le_card_of_injOn (fun p => p.1 + f p.2) ?_ ?_
    · rintro ⟨s, x⟩ hp
      obtain ⟨hs, hx⟩ := mem_product.1 (mem_coe.1 hp)
      rw [mem_coe, mem_box]
      exact fun i => deg_add_lt (hT s hs i) (mem_box.1 (hR T x hx) i)
    · rintro ⟨s, x⟩ hp ⟨t, y⟩ hq he
      simp only at he
      have hs := (mem_product.1 (mem_coe.1 hp)).1
      have ht := (mem_product.1 (mem_coe.1 hq)).1
      have : s = t := hS s hs t ht ⟨y - x, by
        rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm, ← he, add_comm]⟩
      subst this
      rw [hf (add_left_cancel he)]
  rw [card_product, card_box, card_box, pow_add (Fintype.card k ^ n) T R,
    mul_comm _ ((Fintype.card k ^ n) ^ R)] at hc
  exact Nat.le_of_mul_le_mul_right hc (pow_pos (pow_pos Fintype.card_pos _) _)

/-- Coordinates of a vector as a combination of basis vectors. -/
theorem sum_single (c : Fin n → k[X]) : ∑ i, c i • (Pi.single i 1 : Fin n → k[X]) = c := by
  ext j : 1; simp [Finset.sum_apply, Pi.single_apply]

/-- A linear map `k[X]ⁿ → k[X]` raises degrees by a bounded amount. -/
theorem deg_apply_le (f : (Fin n → k[X]) →ₗ[k[X]] k[X]) {B C : ℕ} (c : Fin n → k[X])
    (hc : ∀ i, (c i).natDegree ≤ B) (hC : ∀ i, (f (Pi.single i 1)).natDegree ≤ C) :
    (f c).natDegree ≤ B + C := by
  conv_lhs => rw [← sum_single c]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact natDegree_mul_le.trans (add_le_add (hc i) (hC i))

variable (k) in
/-- A nonzero polynomial divisible by every `X^i - X^j`, `j < i ≤ B`. -/
def ann (B : ℕ) : k[X] := ∏ i ∈ range (B + 1), ∏ j ∈ range i, (X ^ i - X ^ j)

theorem ann_ne_zero (B : ℕ) : ann k B ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj h => by
    have := congrArg natDegree (sub_eq_zero.1 h)
    rw [natDegree_X_pow, natDegree_X_pow] at this
    have := mem_range.1 hj; omega

theorem dvd_ann {B i j : ℕ} (h : j < i) (hi : i ≤ B) : (X ^ i - X ^ j : k[X]) ∣ ann k B :=
  (dvd_prod_of_mem (fun j => (X ^ i - X ^ j : k[X])) (mem_range.2 h)).trans
    (dvd_prod_of_mem (fun i => ∏ j ∈ range i, (X ^ i - X ^ j : k[X])) (mem_range.2 (by omega)))

end Coord

/-! ### Orders and their right ideals -/

section Order

open Polynomial

variable {D : Type} [Ring D]

/-- `I` is a right ideal of finite index in `O`. -/
structure RIdeal (O I : AddSubgroup D) : Prop where
  le : I ≤ O
  mul_mem : ∀ x ∈ I, ∀ y ∈ O, x * y ∈ I
  fin : I.relIndex O ≠ 0

/-- An order in a division ring `D`, with coordinates in `k[X]`. -/
structure Ord (k D : Type) [Field k] [Ring D] where
  O : AddSubgroup D
  one_mem : (1 : D) ∈ O
  mul_mem : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O
  isUnit : ∀ x : D, x ≠ 0 → IsUnit x
  n : ℕ
  n_pos : 0 < n
  e : (Fin n → k[X]) ≃+ O
  /-- The scalars. -/
  σ : k[X] →+* D
  σ_comm : ∀ r z, σ r * z = z * σ r
  e_smul : ∀ (r : k[X]) (c : Fin n → k[X]), (e (r • c) : D) = σ r * e c

namespace Ord

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] (A : Ord k D)

/-- The inclusion of coordinates. -/
def ι : (Fin A.n → k[X]) →+ D := A.O.subtype.comp A.e.toAddMonoidHom

theorem ι_mem (c : Fin A.n → k[X]) : A.ι c ∈ A.O := (A.e c).2

theorem ι_injective : Function.Injective A.ι := fun _ _ h => A.e.injective (Subtype.ext h)

theorem ι_e (x : A.O) : A.ι (A.e.symm x) = x := by simp [ι]

theorem ι_smul (r : k[X]) (c : Fin A.n → k[X]) : A.ι (r • c) = A.σ r * A.ι c := A.e_smul r c

theorem σ_mem (r : k[X]) : A.σ r ∈ A.O := by
  have := A.ι_mem (r • A.e.symm ⟨1, A.one_mem⟩)
  rwa [ι_smul, ι_e, mul_one] at this

theorem σ_ne_zero {r : k[X]} (hr : r ≠ 0) : A.σ r ≠ 0 := fun h => by
  classical
  have : A.ι (r • (Pi.single ⟨0, A.n_pos⟩ 1)) = A.ι 0 := by
    rw [ι_smul, h, zero_mul, map_zero]
  have := congrFun (A.ι_injective this) ⟨0, A.n_pos⟩
  simp [hr] at this

theorem map_comap {I : AddSubgroup D} (h : I ≤ A.O) : (I.comap A.ι).map A.ι = I := by
  refine le_antisymm (AddSubgroup.map_comap_le _ _) fun x hx => ⟨A.e.symm ⟨x, h hx⟩, ?_, A.ι_e _⟩
  show A.ι _ ∈ I
  rwa [A.ι_e]

theorem range_ι : (⊤ : AddSubgroup (Fin A.n → k[X])).map A.ι = A.O := by
  rw [← A.map_comap le_rfl]
  congr 1
  exact (eq_top_iff.2 fun c _ => A.ι_mem c).symm

theorem relIndex_map (H K : AddSubgroup (Fin A.n → k[X])) :
    (H.map A.ι).relIndex (K.map A.ι) = H.relIndex K :=
  AddSubgroup.relIndex_map_map_of_injective _ _ A.ι_injective

theorem index_comap (I : AddSubgroup D) : (I.comap A.ι).index = I.relIndex A.O := by
  rw [← AddSubgroup.relIndex_top_right, AddSubgroup.relIndex_comap, A.range_ι]

/-- Multiplication in coordinates. -/
def cmul (c d : Fin A.n → k[X]) : Fin A.n → k[X] :=
  A.e.symm ⟨A.ι c * A.ι d, A.mul_mem _ (A.ι_mem c) _ (A.ι_mem d)⟩

theorem ι_cmul (c d : Fin A.n → k[X]) : A.ι (A.cmul c d) = A.ι c * A.ι d := A.ι_e _

/-- Left multiplication by `c` in coordinates. -/
def cleft (c : Fin A.n → k[X]) : (Fin A.n → k[X]) →+ (Fin A.n → k[X]) :=
  AddMonoidHom.mk' (A.cmul c) fun a b => A.ι_injective (by simp [ι_cmul, mul_add])

/-- The `l`-th coordinate of right multiplication by `d`. -/
def cright (d : Fin A.n → k[X]) (l : Fin A.n) : (Fin A.n → k[X]) →ₗ[k[X]] k[X] where
  toFun c := A.cmul c d l
  map_add' a b := by
    have : A.cmul (a + b) d = A.cmul a d + A.cmul b d :=
      A.ι_injective (by simp [ι_cmul, add_mul])
    simp [this]
  map_smul' r a := by
    have : A.cmul (r • a) d = r • A.cmul a d :=
      A.ι_injective (by simp [ι_cmul, ι_smul, mul_assoc])
    simp [this]

/-- The `l`-th coordinate of left multiplication by `c`. -/
def cleft' (c : Fin A.n → k[X]) (l : Fin A.n) : (Fin A.n → k[X]) →ₗ[k[X]] k[X] where
  toFun d := A.cmul c d l
  map_add' a b := congrFun ((A.cleft c).map_add a b) l
  map_smul' r a := by
    have : A.cmul c (r • a) = r • A.cmul c a :=
      A.ι_injective (by rw [ι_cmul, ι_smul, ι_smul, ι_cmul, ← mul_assoc, ← mul_assoc, A.σ_comm])
    simp [this]

open Classical in
/-- The size of the structure constants. -/
noncomputable def cst : ℕ :=
  univ.sup fun l => univ.sup fun i => univ.sup fun j =>
    (A.cmul (Pi.single i 1) (Pi.single j 1) l).natDegree

open Classical in
theorem cmul_le (B T : ℕ) (c d : Fin A.n → k[X]) (hc : ∀ i, (c i).natDegree ≤ B)
    (hd : ∀ i, (d i).natDegree ≤ T) (l : Fin A.n) : (A.cmul c d l).natDegree ≤ B + (T + A.cst) :=
  deg_apply_le (A.cright d l) c hc fun i => deg_apply_le (A.cleft' (Pi.single i 1) l) d hd
    fun j => (le_sup (f := fun j => (A.cmul (Pi.single i 1) (Pi.single j 1) l).natDegree)
      (mem_univ j)).trans ((le_sup (f := fun i => univ.sup fun j =>
        (A.cmul (Pi.single i 1) (Pi.single j 1) l).natDegree) (mem_univ i)).trans
      (le_sup (f := fun l => univ.sup fun i => univ.sup fun j =>
        (A.cmul (Pi.single i 1) (Pi.single j 1) l).natDegree) (mem_univ l)))

theorem cleft_inj {c : Fin A.n → k[X]} {g : Dˣ} (hg : (g : D) = A.ι c) :
    Function.Injective (A.cleft c) := fun a b h => by
  have := congrArg A.ι h
  change A.ι (A.cmul c a) = A.ι (A.cmul c b) at this
  rw [ι_cmul, ι_cmul, ← hg] at this
  exact A.ι_injective ((Units.mul_right_inj g).1 this)

theorem map_cleft {c : Fin A.n → k[X]} {g : D} (hg : g = A.ι c) :
    (A.cleft c).range.map A.ι = lmul g A.O := by
  ext x
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨_, A.ι_mem d, by rw [hg]; exact (A.ι_cmul c d).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨A.e.symm ⟨y, hy⟩, rfl⟩, by rw [hg]; exact (A.ι_cmul c _).trans (by rw [A.ι_e]; rfl)⟩

theorem index_cleft {c : Fin A.n → k[X]} {g : Dˣ} (hg : (g : D) = A.ι c) {B : ℕ}
    (hc : ∀ i, (c i).natDegree ≤ B) :
    (A.cleft c).range.index ≠ 0 ∧
      (A.cleft c).range.index ≤ (Fintype.card k ^ A.n) ^ (B + A.cst + 1) :=
  index_range_le (A.cleft c) (A.cleft_inj hg) _ fun T x hx => mem_box.2 fun i =>
    deg_lt_of_le (A.cmul_le B T c x hc (fun i => natDeg_le_of_lt (mem_box.1 hx i)) i) (by omega)

/-- A nonzero multiple of `O` has finite index in `O`. -/
theorem fin_lmul {g : D} (hg : g ∈ A.O) (h0 : g ≠ 0) : (lmul g A.O).relIndex A.O ≠ 0 := by
  obtain ⟨u, rfl⟩ := A.isUnit g h0
  obtain ⟨c, hu⟩ : ∃ c, (u : D) = A.ι c := ⟨_, (A.ι_e ⟨u, hg⟩).symm⟩
  rw [← A.map_cleft hu, ← A.range_ι, A.relIndex_map, AddSubgroup.relIndex_top_right]
  exact (A.index_cleft hu (B := univ.sup fun i => (c i).natDegree) fun i =>
    le_sup (f := fun i => (c i).natDegree) (mem_univ i)).1

/-- The bound on `[I : α O]`. -/
noncomputable def bound : ℕ := (Fintype.card k ^ A.n) ^ (A.cst + 2)

theorem exists_short {I : AddSubgroup D} (hI : RIdeal A.O I) :
    ∃ g : Dˣ, lmul (g : D) A.O ≤ I ∧ (lmul (g : D) A.O).relIndex I ≠ 0 ∧
      (lmul (g : D) A.O).relIndex I ≤ A.bound := by
  classical
  set H := I.comap A.ι
  have hN : H.index ≠ 0 := by rw [A.index_comap]; exact hI.fin
  set Q := Fintype.card k ^ A.n with hQ
  have hb : 1 < Q := Nat.one_lt_pow A.n_pos.ne' Fintype.one_lt_card
  set j := Nat.log Q H.index
  have hB1 : Q ^ j ≤ H.index := Nat.pow_log_le_self _ hN
  have hB2 : H.index < Q ^ (j + 1) := Nat.lt_pow_succ_log_self hb _
  have : Finite ((Fin A.n → k[X]) ⧸ H) := Nat.finite_of_card_ne_zero hN
  have := Fintype.ofFinite ((Fin A.n → k[X]) ⧸ H)
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := box k A.n (j + 1)) (t := (univ : Finset ((Fin A.n → k[X]) ⧸ H)))
    (f := fun c => (c : (Fin A.n → k[X]) ⧸ H))
    (by rwa [card_box, card_univ, ← Nat.card_eq_fintype_card]) (fun _ _ => mem_coe.2 (mem_univ _))
  set c := c₁ - c₂
  have hcH : c ∈ H := by
    have := H.neg_mem (QuotientAddGroup.eq.1 heq)
    rwa [neg_add, neg_neg, ← sub_eq_add_neg] at this
  have hc : ∀ i, (c i).natDegree ≤ j := fun i =>
    Nat.lt_succ_iff.1 (by
      by_cases h : c i = 0
      · rw [h]; simp
      · exact (natDegree_lt_iff_degree_lt h).2 (deg_sub_lt (mem_box.1 hc₁ i) (mem_box.1 hc₂ i)))
  have hc0 : A.ι c ≠ 0 := fun h => hne (sub_eq_zero.1 (A.ι_injective (h.trans (map_zero _).symm)))
  obtain ⟨g, hg⟩ := A.isUnit _ hc0
  obtain ⟨h0, hle⟩ := A.index_cleft hg hc
  have hmap := A.map_cleft hg
  have hsub : lmul (g : D) A.O ≤ I := lmul_le.2 fun y hy => hI.mul_mem _ (hg ▸ hcH) y hy
  have hsub' : (A.cleft c).range ≤ H := fun d hd => hsub (hmap ▸ ⟨d, hd, rfl⟩)
  have hmul := AddSubgroup.relIndex_mul_index hsub'
  refine ⟨g, hsub, ?_⟩
  rw [← hmap, ← A.map_comap hI.le, A.relIndex_map]
  change _ * H.index = _ at hmul
  refine ⟨?_, ?_⟩
  · intro h; rw [h, zero_mul] at hmul; exact h0 hmul.symm
  · have hBpos : 0 < Q ^ j := pow_pos (by omega) _
    refine Nat.le_of_mul_le_mul_right (c := Q ^ j) ?_ hBpos
    calc _ ≤ (A.cleft c).range.relIndex H * H.index := Nat.mul_le_mul_left _ hB1
      _ ≤ Q ^ (j + A.cst + 1) := hmul ▸ hle
      _ ≤ Q ^ (A.cst + 2) * Q ^ j := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- A subgroup of bounded relative index, stable under the scalars, contains `ann B • I`. -/
theorem ann_mem {I J : AddSubgroup D} {B : ℕ} (h0 : J.relIndex I ≠ 0) (hB : J.relIndex I ≤ B)
    (hI : ∀ r, ∀ x ∈ I, A.σ r * x ∈ I) (hJ : ∀ r, ∀ x ∈ J, A.σ r * x ∈ J) {x : D} (hx : x ∈ I) :
    A.σ (ann k B) * x ∈ J := by
  classical
  have : Finite (I ⧸ J.addSubgroupOf I) := Nat.finite_of_card_ne_zero h0
  have := Fintype.ofFinite (I ⧸ J.addSubgroupOf I)
  let y : ℕ → I := fun i => ⟨A.σ (X ^ i) * x, hI _ x hx⟩
  obtain ⟨a, ha, b, hb, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (B + 1)) (t := (univ : Finset (I ⧸ J.addSubgroupOf I)))
    (f := fun i => (y i : I ⧸ J.addSubgroupOf I))
    (by rw [card_range, card_univ, ← Nat.card_eq_fintype_card]; exact Nat.lt_succ_of_le hB)
    (fun _ _ => mem_coe.2 (mem_univ _))
  have hd : -(A.σ (X ^ a) * x) + A.σ (X ^ b) * x ∈ J :=
    AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 heq)
  rw [mem_range] at ha hb
  have key : ∀ a b, b < a → a ≤ B → A.σ (X ^ a - X ^ b) * x ∈ J → A.σ (ann k B) * x ∈ J := by
    intro a b h ha hm
    obtain ⟨t, ht⟩ := dvd_ann (k := k) h ha
    rw [ht, mul_comm, map_mul, mul_assoc]; exact hJ _ _ hm
  rcases lt_or_gt_of_ne hne with h | h
  · exact key b a h (by omega) (by rwa [map_sub, sub_mul, sub_eq_neg_add])
  · refine key a b h (by omega) ?_
    rw [map_sub, sub_mul, show A.σ (X ^ a) * x - A.σ (X ^ b) * x =
      -(-(A.σ (X ^ a) * x) + A.σ (X ^ b) * x) by abel]
    exact J.neg_mem hd

/-- Every right ideal of finite index in `O` is a left translate of one of finitely many
lattices. -/
theorem finite_classes : ∃ 𝒥 : Set (AddSubgroup D), 𝒥.Finite ∧
    ∀ I, RIdeal A.O I → ∃ J ∈ 𝒥, ∃ g : Dˣ, lmul (g : D) J = I := by
  set F := ann k A.bound
  have hF : F ≠ 0 := ann_ne_zero _
  obtain ⟨u, hu⟩ := A.isUnit _ (A.σ_ne_zero hF)
  refine ⟨_, finite_between (A.fin_lmul (A.σ_mem F) (A.σ_ne_zero hF)), fun I hI => ?_⟩
  obtain ⟨g, hle, h0, hbd⟩ := A.exists_short hI
  refine ⟨lmul (↑(u * g⁻¹) : D) I, ⟨?_, ?_⟩, g * u⁻¹, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨(g : D) * d, hle (mul_mem_lmul hd), ?_⟩
    change ((u * g⁻¹ : Dˣ) : D) * _ = A.σ F * d
    rw [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, hu]
  · refine lmul_le.2 fun x hx => ?_
    have hx' : A.σ F * x ∈ lmul (g : D) A.O := A.ann_mem h0 hbd
      (fun r x hx => by rw [A.σ_comm]; exact hI.mul_mem _ hx _ (A.σ_mem r))
      (fun r x hx => by
        obtain ⟨y, hy, rfl⟩ := mem_lmul.1 hx
        exact mem_lmul.2 ⟨A.σ r * y, A.mul_mem _ (A.σ_mem r) _ hy, by
          rw [← mul_assoc, ← mul_assoc, A.σ_comm]⟩) hx
    obtain ⟨y, hy, hyx⟩ := mem_lmul.1 hx'
    have : ((u * g⁻¹ : Dˣ) : D) * x = y := by
      rw [Units.val_mul, hu, A.σ_comm, mul_assoc, ← hyx, Units.inv_mul_cancel_left]
    rwa [this]
  · rw [lmul_lmul, ← Units.val_mul]; simp [lmul_one]

end Ord

end Order

end

end OrbitCount
