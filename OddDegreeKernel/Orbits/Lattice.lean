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

public import OddDegreeKernel.Prelude

/-!
# Finiteness of the class set of right ideals of an order

Lattices are additive subgroups of a ring `D`. For an order `O` with a finite `ℤ`-basis,
every right `O`-ideal of finite index in `O` is a left translate of one of finitely many lattices.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open Finset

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

variable {n : ℕ}

/-- The integer box `[lo, hi)ⁿ`. -/
def box (n : ℕ) (lo hi : ℤ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Ico lo hi

theorem mem_box {lo hi : ℤ} {c : Fin n → ℤ} : c ∈ box n lo hi ↔ ∀ i, lo ≤ c i ∧ c i < hi := by
  simp [box]

theorem card_box (lo : ℤ) (w : ℕ) : (box n lo (lo + w)).card = w ^ n := by
  simp [box]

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

/-- An injective endomorphism of `ℤⁿ` that expands boxes by at most `R` has cokernel of
size at most `(2R+2)ⁿ`. -/
theorem index_range_le (f : (Fin n → ℤ) →+ (Fin n → ℤ)) (hf : Function.Injective f) (R : ℕ)
    (hR : ∀ T : ℕ, ∀ x ∈ box n 0 T, ∀ i, |f x i| ≤ R * T) :
    f.range.index ≠ 0 ∧ f.range.index ≤ (2 * R + 2) ^ n := by
  classical
  refine index_le_of_bound _ _ fun S hS => ?_
  set M : ℕ := S.sup fun s => univ.sup fun i => (s i).natAbs
  have hM : ∀ s ∈ S, ∀ i, |s i| ≤ M := fun s hs i => by
    have : (s i).natAbs ≤ M :=
      (le_sup (f := fun i => (s i).natAbs) (mem_univ i)).trans
        (le_sup (f := fun s : Fin n → ℤ => univ.sup fun i => (s i).natAbs) hs)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  set T : ℕ := M + 1
  have hT : (0 : ℤ) < T := by positivity
  have hMT : (M : ℤ) < T := by simp [T]
  have hc : (S ×ˢ box n 0 T).card ≤ (box n (-((R + 1) * T)) (-((R + 1) * T) + ((2 * R + 2) * T : ℕ))).card := by
    refine card_le_card_of_injOn (fun p => p.1 + f p.2) ?_ ?_
    · rintro ⟨s, x⟩ hp
      obtain ⟨hs, hx⟩ := mem_product.1 (mem_coe.1 hp)
      rw [mem_coe, mem_box]
      intro i
      have h1 := abs_le.1 (hM s hs i)
      have h2 := abs_le.1 (hR T x hx i)
      simp only [Pi.add_apply]
      push_cast
      constructor <;> linarith
    · rintro ⟨s, x⟩ hp ⟨t, y⟩ hq he
      simp only at he
      have hs := (mem_product.1 (mem_coe.1 hp)).1
      have ht := (mem_product.1 (mem_coe.1 hq)).1
      have : s = t := hS s hs t ht ⟨y - x, by rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm, ← he, add_comm]⟩
      subst this
      rw [hf (add_left_cancel he)]
  rw [card_product, card_box, show (T : ℤ) = 0 + T from (zero_add _).symm, card_box, mul_pow] at hc
  exact Nat.le_of_mul_le_mul_right hc (by positivity)

/-- Coordinates of a vector as a combination of basis vectors. -/
theorem sum_singleZ (c : Fin n → ℤ) : ∑ i, c i • (Pi.single i 1 : Fin n → ℤ) = c := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- An additive map `ℤⁿ → ℤ` is bounded linearly. -/
theorem abs_apply_le (f : (Fin n → ℤ) →+ ℤ) (B : ℤ) (c : Fin n → ℤ) (hc : ∀ i, |c i| ≤ B) :
    |f c| ≤ B * ∑ i, |f (Pi.single i 1)| := by
  conv_lhs => rw [← sum_singleZ c]
  rw [map_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_zsmul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

end Coord

/-! ### Orders and their right ideals -/

section Order

variable {D : Type} [Ring D]

/-- `I` is a right ideal of finite index in `O`. -/
structure RIdeal (O I : AddSubgroup D) : Prop where
  le : I ≤ O
  mul_mem : ∀ x ∈ I, ∀ y ∈ O, x * y ∈ I
  fin : I.relIndex O ≠ 0

/-- An order in a division ring `D`, with integer coordinates. -/
structure Ord (D : Type) [Ring D] where
  O : AddSubgroup D
  one_mem : (1 : D) ∈ O
  mul_mem : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O
  isUnit : ∀ x : D, x ≠ 0 → IsUnit x
  n : ℕ
  n_pos : 0 < n
  e : (Fin n → ℤ) ≃+ O

namespace Ord

variable (A : Ord D)

/-- The inclusion of coordinates. -/
def ι : (Fin A.n → ℤ) →+ D := A.O.subtype.comp A.e.toAddMonoidHom

theorem ι_mem (c : Fin A.n → ℤ) : A.ι c ∈ A.O := (A.e c).2

theorem ι_injective : Function.Injective A.ι := fun _ _ h => A.e.injective (Subtype.ext h)

theorem ι_e (x : A.O) : A.ι (A.e.symm x) = x := by simp [ι]

theorem map_comap {I : AddSubgroup D} (h : I ≤ A.O) : (I.comap A.ι).map A.ι = I := by
  refine le_antisymm (AddSubgroup.map_comap_le _ _) fun x hx => ⟨A.e.symm ⟨x, h hx⟩, ?_, A.ι_e _⟩
  show A.ι _ ∈ I
  rwa [A.ι_e]

theorem range_ι : (⊤ : AddSubgroup (Fin A.n → ℤ)).map A.ι = A.O := by
  rw [← A.map_comap le_rfl]
  congr 1
  exact (eq_top_iff.2 fun c _ => A.ι_mem c).symm

theorem relIndex_map (H K : AddSubgroup (Fin A.n → ℤ)) :
    (H.map A.ι).relIndex (K.map A.ι) = H.relIndex K :=
  AddSubgroup.relIndex_map_map_of_injective _ _ A.ι_injective

theorem index_comap (I : AddSubgroup D) : (I.comap A.ι).index = I.relIndex A.O := by
  rw [← AddSubgroup.relIndex_top_right, AddSubgroup.relIndex_comap, A.range_ι]

/-- Multiplication in coordinates. -/
def cmul (c d : Fin A.n → ℤ) : Fin A.n → ℤ := A.e.symm ⟨A.ι c * A.ι d, A.mul_mem _ (A.ι_mem c) _ (A.ι_mem d)⟩

theorem ι_cmul (c d : Fin A.n → ℤ) : A.ι (A.cmul c d) = A.ι c * A.ι d := A.ι_e _

/-- Left multiplication by `c` in coordinates. -/
def cleft (c : Fin A.n → ℤ) : (Fin A.n → ℤ) →+ (Fin A.n → ℤ) :=
  AddMonoidHom.mk' (A.cmul c) fun a b => A.ι_injective (by simp [ι_cmul, mul_add])

/-- The `k`-th coordinate of right multiplication by `d`. -/
def cright (d : Fin A.n → ℤ) (k : Fin A.n) : (Fin A.n → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun c => A.cmul c d k) fun a b => by
    have : A.cmul (a + b) d = A.cmul a d + A.cmul b d := A.ι_injective (by simp [ι_cmul, add_mul])
    simp [this]

/-- The size of the structure constants. -/
def cst : ℕ := ∑ k, ∑ i, ∑ j, (A.cmul (Pi.single i 1) (Pi.single j 1) k).natAbs

theorem cmul_le (B T : ℕ) (c d : Fin A.n → ℤ) (hc : ∀ i, |c i| ≤ B) (hd : ∀ i, |d i| ≤ T)
    (k : Fin A.n) : |A.cmul c d k| ≤ (A.cst * B : ℕ) * (T : ℤ) := by
  have h1 : |A.cmul c d k| ≤ B * ∑ i, |A.cmul (Pi.single i 1) d k| := abs_apply_le (A.cright d k) B c hc
  have h2 : ∀ i, |A.cmul (Pi.single i 1) d k| ≤ T * ∑ j, |A.cmul (Pi.single i 1) (Pi.single j 1) k| :=
    fun i => abs_apply_le ((Pi.evalAddMonoidHom (fun _ => ℤ) k).comp (A.cleft (Pi.single i 1))) T d hd
  have h3 : (∑ i, ∑ j, |A.cmul (Pi.single i 1) (Pi.single j 1) k|) ≤ (A.cst : ℤ) := by
    have := single_le_sum (f := fun k => ∑ i, ∑ j, (A.cmul (Pi.single i 1) (Pi.single j 1) k).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
    simp only [Int.abs_eq_natAbs]
    exact_mod_cast this
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [← mul_sum] at h4
  have hB : (0 : ℤ) ≤ B := by positivity
  calc |A.cmul c d k| ≤ B * (T * A.cst) :=
        h1.trans (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hB)
    _ = _ := by push_cast; ring

/-- The bound on `[I : α O]`. -/
def bound : ℕ := (4 * A.cst + 2) ^ A.n

theorem exists_short {I : AddSubgroup D} (hI : RIdeal A.O I) :
    ∃ g : Dˣ, lmul (g : D) A.O ≤ I ∧ (lmul (g : D) A.O).relIndex I ≠ 0 ∧
      (lmul (g : D) A.O).relIndex I ≤ A.bound := by
  classical
  set H := I.comap A.ι
  have hN : H.index ≠ 0 := by rw [A.index_comap]; exact hI.fin
  have hb : 1 < 2 ^ A.n := Nat.one_lt_two_pow A.n_pos.ne'
  set j := Nat.log (2 ^ A.n) H.index
  set B := 2 ^ j with hBdef
  have hB1 : B ^ A.n ≤ H.index := by
    rw [hBdef, ← pow_mul, mul_comm, pow_mul]; exact Nat.pow_log_le_self _ hN
  have hB2 : H.index < (2 * B) ^ A.n := by
    rw [hBdef, ← pow_succ', ← pow_mul, mul_comm, pow_mul]; exact Nat.lt_pow_succ_log_self hb _
  have : Finite ((Fin A.n → ℤ) ⧸ H) := Nat.finite_of_card_ne_zero hN
  have := Fintype.ofFinite ((Fin A.n → ℤ) ⧸ H)
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := box A.n 0 (0 + ((2 * B : ℕ) : ℤ))) (t := (univ : Finset ((Fin A.n → ℤ) ⧸ H)))
    (f := fun c => (c : (Fin A.n → ℤ) ⧸ H))
    (by rwa [card_box, card_univ, ← Nat.card_eq_fintype_card]) (fun _ _ => mem_coe.2 (mem_univ _))
  set c := c₁ - c₂
  have hcH : c ∈ H := by
    have := H.neg_mem (QuotientAddGroup.eq.1 heq)
    rwa [neg_add, neg_neg, ← sub_eq_add_neg] at this
  have hc : ∀ i, |c i| ≤ (2 * B : ℕ) := fun i => by
    have h1 := mem_box.1 hc₁ i
    have h2 := mem_box.1 hc₂ i
    simp only [c, Pi.sub_apply, abs_le]
    omega
  have hc0 : A.ι c ≠ 0 := fun h => hne (sub_eq_zero.1 (A.ι_injective (h.trans (map_zero _).symm)))
  obtain ⟨g, hg⟩ := A.isUnit _ hc0
  have hinj : Function.Injective (A.cleft c) := fun a b h => by
    have := congrArg A.ι h
    change A.ι (A.cmul c a) = A.ι (A.cmul c b) at this
    rw [ι_cmul, ι_cmul, ← hg] at this
    exact A.ι_injective ((Units.mul_right_inj g).1 this)
  obtain ⟨h0, hle⟩ := index_range_le (A.cleft c) hinj (A.cst * (2 * B)) fun T x hx i =>
    A.cmul_le _ _ c x hc (fun i => by have := mem_box.1 hx i; rw [abs_le]; omega) i
  have hmap : (A.cleft c).range.map A.ι = lmul (g : D) A.O := by
    ext x
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨_, A.ι_mem d, by rw [hg]; exact (A.ι_cmul c d).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨A.e.symm ⟨y, hy⟩, rfl⟩, by rw [hg]; exact (A.ι_cmul c _).trans (by rw [A.ι_e]; rfl)⟩
  have hsub : lmul (g : D) A.O ≤ I := lmul_le.2 fun y hy => hI.mul_mem _ (hg ▸ hcH) y hy
  have hsub' : (A.cleft c).range ≤ H := fun d hd => hsub (hmap ▸ ⟨d, hd, rfl⟩)
  have hmul := AddSubgroup.relIndex_mul_index hsub'
  refine ⟨g, hsub, ?_⟩
  rw [← hmap, ← A.map_comap hI.le, A.relIndex_map]
  change _ * H.index = _ at hmul
  refine ⟨?_, ?_⟩
  · intro h; rw [h, zero_mul] at hmul; exact h0 hmul.symm
  · have hBpos : 0 < B ^ A.n := by positivity
    refine Nat.le_of_mul_le_mul_right (c := B ^ A.n) ?_ hBpos
    calc _ ≤ (A.cleft c).range.relIndex H * H.index := Nat.mul_le_mul_left _ hB1
      _ ≤ (2 * (A.cst * (2 * B)) + 2) ^ A.n := hmul ▸ hle
      _ ≤ ((4 * A.cst + 2) * B) ^ A.n := by
        refine Nat.pow_le_pow_left ?_ _
        have : 1 ≤ B := Nat.one_le_two_pow
        have : (4 * A.cst + 2) * B = 2 * (A.cst * (2 * B)) + 2 * B := by ring
        omega
      _ = _ := mul_pow _ _ _

/-- Every right ideal of finite index in `O` is a left translate of one of finitely many
lattices. -/
theorem finite_classes : ∃ 𝒥 : Set (AddSubgroup D), 𝒥.Finite ∧
    ∀ I, RIdeal A.O I → ∃ J ∈ 𝒥, ∃ g : Dˣ, lmul (g : D) J = I := by
  set F := A.bound.factorial
  have hF : F ≠ 0 := Nat.factorial_ne_zero _
  -- `M • ⊤` in coordinates
  let M : AddSubgroup (Fin A.n → ℤ) := (nsmulAddMonoidHom (α := Fin A.n → ℤ) F).range
  have hM : M.index ≠ 0 := by
    rw [AddSubgroup.index_range_nsmul]; exact pow_ne_zero _ hF
  have hM' : (M.map A.ι).relIndex A.O ≠ 0 := by
    rw [← A.range_ι, A.relIndex_map, AddSubgroup.relIndex_top_right]; exact hM
  have hF0 : (F : D) ≠ 0 := fun h => by
    have : A.ι (F • (Pi.single ⟨0, A.n_pos⟩ 1)) = A.ι 0 := by
      rw [map_nsmul, nsmul_eq_mul, h, zero_mul, map_zero]
    have := congrFun (A.ι_injective this) ⟨0, A.n_pos⟩
    simp [hF] at this
  obtain ⟨u, hu⟩ := A.isUnit _ hF0
  refine ⟨_, finite_between hM', fun I hI => ?_⟩
  obtain ⟨g, hle, h0, hbd⟩ := A.exists_short hI
  refine ⟨lmul (↑(u * g⁻¹) : D) I, ⟨?_, ?_⟩, g * u⁻¹, ?_⟩
  · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    refine ⟨(g : D) * A.ι d, hle (mul_mem_lmul (A.ι_mem d)), ?_⟩
    change ((u * g⁻¹ : Dˣ) : D) * _ = A.ι (F • d)
    rw [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, hu, map_nsmul, nsmul_eq_mul]
  · refine lmul_le.2 fun x hx => ?_
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hbd
    have hx' : F • x ∈ lmul (g : D) A.O := by
      rw [show F = _ from hm, mul_comm, mul_smul]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_relIndex_mem _ hx) _
    obtain ⟨y, hy, hyx⟩ := mem_lmul.1 hx'
    have : ((u * g⁻¹ : Dˣ) : D) * x = y := by
      rw [Units.val_mul, hu, mul_assoc, ← nsmul_eq_mul, ← mul_smul_comm, ← hyx,
        Units.inv_mul_cancel_left]
    rwa [this]
  · rw [lmul_lmul, ← Units.val_mul]; simp [lmul_one]

end Ord

end Order

end CountPart.OR
