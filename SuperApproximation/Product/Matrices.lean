/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
Functoriality/SmallRank/GroupTheory/Adequacy/PolynomialTranslations.lean, licensed under the Apache License, Version 2.0.
Modifications: the argument is restated in the setting and notation of this
development.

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

public import SuperApproximation.Dimension.Geometry

/-!
# Zariski geometry of sets of matrices

Sets of square matrices, their closures and dimensions, polynomial maps between them, and
groups of matrices. Some arguments follow constantterm/gln,
Functoriality/SmallRank/GroupTheory/Adequacy/PolynomialTranslations.lean (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Shared.Dim

namespace ProductTheory

noncomputable section

abbrev Mat (ι K : Type) := Matrix ι ι K
abbrev MP (ι K : Type) [CommSemiring K] := MvPolynomial (ι × ι) K

section Basic
variable {ι K : Type}

/-- Coordinates of a matrix. -/
def co (g : Mat ι K) : ι × ι → K := fun ij => g ij.1 ij.2

/-- The matrix with given coordinates. -/
def ofCo (s : ι × ι → K) : Mat ι K := Matrix.of fun i j => s (i, j)

@[simp] theorem ofCo_co (g : Mat ι K) : ofCo (co g) = g := rfl
@[simp] theorem co_ofCo (s : ι × ι → K) : co (ofCo s) = s := rfl

theorem co_inj : Function.Injective (co : Mat ι K → ι × ι → K) := fun a b h => congrArg ofCo h

/-- Coordinates of a set of matrices. -/
def cs (S : Set (Mat ι K)) : Set (ι × ι → K) := ofCo ⁻¹' S

@[simp] theorem co_mem_cs {S : Set (Mat ι K)} {g : Mat ι K} : co g ∈ cs S ↔ g ∈ S := Iff.rfl

theorem cs_mono {S T : Set (Mat ι K)} (h : S ⊆ T) : cs S ⊆ cs T := fun _ hx => h hx

end Basic

section Geo
variable {σ τ K : Type} [Field K]

/-- `P` vanishes on `S`. -/
def Van (S : Set (σ → K)) (P : MvPolynomial σ K) : Prop := ∀ s ∈ S, eval s P = 0

/-- The Zariski closure. -/
def zcl (S : Set (σ → K)) : Set (σ → K) := {y | ∀ P, Van S P → eval y P = 0}

theorem sub_zcl (S : Set (σ → K)) : S ⊆ zcl S := fun s hs _ h => h s hs

theorem zcl_mono {S T : Set (σ → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hy P hP => hy P fun s hs => hP s (h hs)

theorem van_zcl {S : Set (σ → K)} {P : MvPolynomial σ K} : Van (zcl S) P ↔ Van S P :=
  ⟨fun h s hs => h s (sub_zcl S hs), fun h _ hy => hy P h⟩

theorem zcl_zcl (S : Set (σ → K)) : zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hy P hP => hy P (van_zcl.2 hP)) (sub_zcl _)

theorem dim_zcl {S : Set (σ → K)} {d : ℕ} (h : DimLt S d) : DimLt (zcl S) d := fun f => by
  obtain ⟨Q, hQ, h⟩ := h f
  refine ⟨Q, hQ, fun y hy => ?_⟩
  rw [← Geo'.ev_aeval]
  exact hy _ fun s hs => by rw [Geo'.ev_aeval]; exact h s hs

theorem irr_zcl {S : Set (σ → K)} (h : Irr S) : Irr (zcl S) :=
  ⟨h.1.mono (sub_zcl S), fun P Q hPQ =>
    (h.2 P Q fun s hs => hPQ s (sub_zcl S hs)).imp van_zcl.2 van_zcl.2⟩

theorem irr_congr {S T : Set (σ → K)} (h : ∀ P, Van S P ↔ Van T P) (hS : Irr S) (hT : T.Nonempty) :
    Irr T := by
  refine ⟨hT, fun P Q hPQ => ?_⟩
  have : Van S (P * Q) := (h _).2 fun s hs => by rw [map_mul]; exact hPQ s hs
  exact (hS.2 P Q fun s hs => by simpa using this s hs).imp (h P).1 (h Q).1

theorem dim_congr {S T : Set (σ → K)} (h : ∀ P, Van S P → Van T P) {d : ℕ} (hS : DimLt S d) :
    DimLt T d :=
  Geo'.mono (show T ⊆ zcl S from fun y hy P hP => h P hP y hy) le_rfl (dim_zcl hS)

/-- A subset of full dimension of an irreducible set is dense. -/
theorem same_zero {S T : Set (σ → K)} {a : ℕ} (hST : S ⊆ T) (hT : Irr T)
    (hd : DimLt T (a + 1)) (hn : ¬ DimLt S a) {P : MvPolynomial σ K} (hP : Van S P) : Van T P := by
  by_contra hc
  unfold Van at hc
  push Not at hc
  have hc' := Geo'.cut P hT hd hc
  refine hn (Geo'.mono ?_ le_rfl hc')
  exact fun s hs => ⟨fun R hR => hR s (hST hs), hP s hs⟩

/-- `f` is given by polynomials. -/
def IsPMap (f : (σ → K) → τ → K) : Prop := ∃ φ : τ → MvPolynomial σ K, pmap φ = f

theorem IsPMap.pull {f : (σ → K) → τ → K} (hf : IsPMap f) (P : MvPolynomial τ K) :
    ∃ Q : MvPolynomial σ K, ∀ s, eval s Q = eval (f s) P := by
  obtain ⟨φ, rfl⟩ := hf
  exact ⟨aeval φ P, fun s => Geo'.ev_aeval s φ P⟩

theorem IsPMap.dim {f : (σ → K) → τ → K} (hf : IsPMap f) {S : Set (σ → K)} {d : ℕ}
    (h : DimLt S d) : DimLt (f '' S) d := by
  obtain ⟨φ, rfl⟩ := hf; exact Geo'.image_dim φ h

theorem IsPMap.irr {f : (σ → K) → τ → K} (hf : IsPMap f) {S : Set (σ → K)}
    (h : Irr S) : Irr (f '' S) := by
  obtain ⟨φ, rfl⟩ := hf; exact Geo'.image_irr φ h

theorem IsPMap.zcl {f : (σ → K) → τ → K} (hf : IsPMap f) {S : Set (σ → K)} {T : Set (τ → K)}
    (h : ∀ s ∈ S, f s ∈ zcl T) {y : σ → K} (hy : y ∈ zcl S) : f y ∈ zcl T := fun P hP => by
  obtain ⟨Q, hQ⟩ := hf.pull P
  rw [← hQ]
  exact hy Q fun s hs => by rw [hQ]; exact h s hs P hP

end Geo

section Mats
variable {ι K : Type} [Field K]

/-- Evaluation at a matrix. -/
def ev (g : Mat ι K) : MP ι K →+* K := eval (co g)

@[simp] theorem ev_X (g : Mat ι K) (i j : ι) : ev g (X (i, j)) = g i j := eval_X _

@[simp] theorem ev_C (g : Mat ι K) (a : K) : ev g (C a) = a := eval_C _

/-- `P` vanishes on the set `S` of matrices. -/
def MVan (S : Set (Mat ι K)) (P : MP ι K) : Prop := ∀ g ∈ S, ev g P = 0

theorem mvan_iff {S : Set (Mat ι K)} {P : MP ι K} : Van (cs S) P ↔ MVan S P :=
  ⟨fun h g hg => h (co g) hg, fun h s hs => h (ofCo s) hs⟩

/-- Closure of a set of matrices. -/
def mcl (S : Set (Mat ι K)) : Set (Mat ι K) := {g | ∀ P, MVan S P → ev g P = 0}

theorem cs_mcl (S : Set (Mat ι K)) : cs (mcl S) = zcl (cs S) := by
  ext s
  exact ⟨fun h P hP => h P (mvan_iff.1 hP), fun h P hP => h P (mvan_iff.2 hP)⟩

theorem sub_mcl (S : Set (Mat ι K)) : S ⊆ mcl S := fun s hs _ h => h s hs

theorem mvan_mcl {S : Set (Mat ι K)} {P : MP ι K} : MVan (mcl S) P ↔ MVan S P :=
  ⟨fun h s hs => h s (sub_mcl S hs), fun h _ hy => hy P h⟩

theorem mcl_mono {S T : Set (Mat ι K)} (h : S ⊆ T) : mcl S ⊆ mcl T :=
  fun _ hy P hP => hy P fun s hs => hP s (h hs)

theorem mcl_mcl (S : Set (Mat ι K)) : mcl (mcl S) = mcl S :=
  Set.Subset.antisymm (fun _ hy P hP => hy P (mvan_mcl.2 hP)) (sub_mcl _)

/-- Dimension `< d` for a set of matrices. -/
def MDim (S : Set (Mat ι K)) (d : ℕ) : Prop := DimLt (cs S) d

/-- Irreducibility for a set of matrices. -/
def MIrr (S : Set (Mat ι K)) : Prop := Irr (cs S)

theorem MDim.mono {S T : Set (Mat ι K)} {d e : ℕ} (h : S ⊆ T) (hde : d ≤ e) (hT : MDim T d) :
    MDim S e := Geo'.mono (cs_mono h) hde hT

theorem MDim.cl {S : Set (Mat ι K)} {d : ℕ} (h : MDim S d) : MDim (mcl S) d := by
  unfold MDim; rw [cs_mcl]; exact dim_zcl h

theorem MIrr.cl {S : Set (Mat ι K)} (h : MIrr S) : MIrr (mcl S) := by
  unfold MIrr; rw [cs_mcl]; exact irr_zcl h

theorem MIrr.nonempty {S : Set (Mat ι K)} (h : MIrr S) : S.Nonempty :=
  let ⟨s, hs⟩ := h.1; ⟨ofCo s, hs⟩

theorem msame_zero {S T : Set (Mat ι K)} {a : ℕ} (hST : S ⊆ T) (hT : MIrr T)
    (hd : MDim T (a + 1)) (hn : ¬ MDim S a) {P : MP ι K} (hP : MVan S P) : MVan T P :=
  mvan_iff.1 (same_zero (cs_mono hST) hT hd hn (mvan_iff.2 hP))

theorem mcl_sub_of_dim {S T : Set (Mat ι K)} {a : ℕ} (hST : S ⊆ mcl T) (hT : MIrr T)
    (hd : MDim T (a + 1)) (hn : ¬ MDim S a) : mcl T ⊆ mcl S :=
  fun _ hy P hP => msame_zero hST hT.cl hd.cl hn hP _ hy

theorem mdim_union {S T : Set (Mat ι K)} {d : ℕ} (h1 : MDim S d) (h2 : MDim T d) :
    MDim (S ∪ T) d := Geo'.union h1 h2

theorem mdim_empty (d : ℕ) : MDim (∅ : Set (Mat ι K)) d := Geo'.empty d

theorem mdim_biUnion {α : Type} (t : Finset α) (S : α → Set (Mat ι K)) {d : ℕ}
    (h : ∀ a ∈ t, MDim (S a) d) : MDim (⋃ a ∈ t, S a) d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mdim_empty d
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact mdim_union (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem mdim_zero {S : Set (Mat ι K)} : MDim S 0 ↔ S = ∅ := by
  unfold MDim
  rw [Geo'.zero]
  exact ⟨fun h => Set.eq_empty_iff_forall_notMem.2 fun g hg => (h ▸ (show co g ∈ cs S from hg) :),
    fun h => by subst h; rfl⟩

theorem mdim_one [Fintype ι] {S : Set (Mat ι K)} : MDim S 1 ↔ S.Finite := by
  unfold MDim
  rw [Geo'.one]
  exact ⟨fun h => (h.image ofCo).subset fun g hg => ⟨co g, hg, rfl⟩,
    fun h => (h.image co).subset fun s hs => ⟨ofCo s, hs, rfl⟩⟩

theorem mdim_univ [Fintype ι] (S : Set (Mat ι K)) : MDim S (Fintype.card (ι × ι) + 1) :=
  Geo'.mono (Set.subset_univ _) le_rfl Geo'.dim_univ

theorem mexact_dim [Fintype ι] {S : Set (Mat ι K)} (hS : S.Nonempty) :
    ∃ j, ¬ MDim S j ∧ MDim S (j + 1) := by
  classical
  have hex : ∃ d, MDim S d := ⟨_, mdim_univ S⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    rcases h : Nat.find hex with _ | j
    · have := Nat.find_spec hex
      rw [h] at this
      exact absurd (mdim_zero.1 this) hS.ne_empty
    · exact ⟨j, rfl⟩
  exact ⟨j, Nat.find_min hex (by omega), hj ▸ Nat.find_spec hex⟩

/-- The generic matrix. -/
def gen (ι K : Type) [Field K] : Mat ι (MP ι K) := Matrix.of fun i j => X (i, j)

/-- A constant matrix over polynomials. -/
def cst {σ : Type} (g : Mat ι K) : Mat ι (MvPolynomial σ K) := g.map C

@[simp] theorem ev_gen (g : Mat ι K) : (gen ι K).map (ev g) = g := by
  ext i j; simp [gen]

@[simp] theorem ev_cst (g a : Mat ι K) : (cst a).map (ev g) = a := by
  ext i j; simp [cst]

theorem ev_co {τ : Type} (g : Mat ι K) (M : Mat τ (MP ι K)) : pmap (co M) (co g) = co (M.map (ev g)) :=
  rfl

/-- `f` is a polynomial map of matrices. -/
def IsMMap (f : Mat ι K → Mat ι K) : Prop := ∃ M : Mat ι (MP ι K), ∀ g, M.map (ev g) = f g

theorem isMMap_of (M : Mat ι (MP ι K)) : IsMMap fun g => M.map (ev g) := ⟨M, fun _ => rfl⟩

theorem IsMMap.pmap {f : Mat ι K → Mat ι K} (hf : IsMMap f) : IsPMap fun s => co (f (ofCo s)) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨co M, funext fun s => by rw [← hM]; rfl⟩

theorem cs_image (f : Mat ι K → Mat ι K) (S : Set (Mat ι K)) :
    cs (f '' S) = (fun s => co (f (ofCo s))) '' cs S := by
  ext s
  exact ⟨fun ⟨g, hg, e⟩ => ⟨co g, hg, congrArg co e⟩, fun ⟨t, ht, e⟩ => ⟨ofCo t, ht, congrArg ofCo e⟩⟩

theorem IsMMap.pull {f : Mat ι K → Mat ι K} (hf : IsMMap f) (P : MP ι K) :
    ∃ Q : MP ι K, ∀ g, ev g Q = ev (f g) P := by
  obtain ⟨Q, hQ⟩ := hf.pmap.pull P
  exact ⟨Q, fun g => hQ (co g)⟩

theorem IsMMap.dim {f : Mat ι K → Mat ι K} (hf : IsMMap f) {S : Set (Mat ι K)} {d : ℕ}
    (h : MDim S d) : MDim (f '' S) d := by
  unfold MDim; rw [cs_image]; exact hf.pmap.dim h

theorem IsMMap.irr {f : Mat ι K → Mat ι K} (hf : IsMMap f) {S : Set (Mat ι K)}
    (h : MIrr S) : MIrr (f '' S) := by
  unfold MIrr; rw [cs_image]; exact hf.pmap.irr h

theorem IsMMap.cl {f : Mat ι K → Mat ι K} (hf : IsMMap f) {S T : Set (Mat ι K)}
    (h : ∀ s ∈ S, f s ∈ mcl T) {y : Mat ι K} (hy : y ∈ mcl S) : f y ∈ mcl T := fun P hP => by
  obtain ⟨Q, hQ⟩ := hf.pull P
  rw [← hQ]
  exact hy Q fun s hs => by rw [hQ]; exact h s hs P hP

theorem IsMMap.comp {f g : Mat ι K → Mat ι K} (hf : IsMMap f) (hg : IsMMap g) :
    IsMMap fun x => f (g x) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨M.map (aeval (co N)), fun x => ?_⟩
  show _ = f (g x)
  rw [← hM, ← hN]
  ext i j
  exact Geo'.ev_aeval (co x) (co N) (M i j)

variable [Fintype ι]

theorem isMMap_mul (a b : Mat ι K) : IsMMap fun x => a * x * b :=
  ⟨cst a * gen ι K * cst b, fun g => by simp [Matrix.map_mul]⟩

theorem isMMap_mulL (a : Mat ι K) : IsMMap fun x => a * x :=
  ⟨cst a * gen ι K, fun g => by simp [Matrix.map_mul]⟩

theorem isMMap_mulR (a : Mat ι K) : IsMMap fun x => x * a :=
  ⟨gen ι K * cst a, fun g => by simp [Matrix.map_mul]⟩

/-- A linear map of matrices is polynomial. -/
theorem isMMap_lin (L : Mat ι K →ₗ[K] Mat ι K) : IsMMap L := by
  let e : (ι × ι → K) ≃ₗ[K] Mat ι K :=
    { toFun := ofCo, invFun := co, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  obtain ⟨φ, hφ⟩ := Geo'.lin_pmap (e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap)
  exact ⟨ofCo φ, fun g => congrArg ofCo (congrFun hφ (co g))⟩

/-- A linear form on matrices is polynomial. -/
theorem exists_lin_poly (L : Mat ι K →ₗ[K] K) : ∃ P : MP ι K, ∀ g, ev g P = L g := by
  classical
  refine ⟨∑ ij : ι × ι, C (L (Matrix.single ij.1 ij.2 1)) * X ij, fun g => ?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single g]
  simp only [map_sum, map_mul, ev_C, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ev_X, mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The entries of a polynomial matrix expression vanish on the closure. -/
theorem mcl_eq {S : Set (Mat ι K)} {τ ρ : Type} (A B : Mat ι K → Matrix τ ρ K)
    (hA : ∀ i j, ∃ P : MP ι K, ∀ g, ev g P = A g i j - B g i j) (h : ∀ g ∈ S, A g = B g)
    {y : Mat ι K} (hy : y ∈ mcl S) : A y = B y := by
  ext i j
  obtain ⟨P, hP⟩ := hA i j
  have := hy P fun g hg => by rw [hP, h g hg, sub_self]
  rwa [hP, sub_eq_zero] at this

theorem mcl_eq' {S : Set (Mat ι K)} {τ ρ : Type} (A B : Matrix τ ρ (MP ι K))
    (h : ∀ g ∈ S, A.map (ev g) = B.map (ev g)) {y : Mat ι K} (hy : y ∈ mcl S) :
    A.map (ev y) = B.map (ev y) :=
  mcl_eq (fun g => A.map (ev g)) (fun g => B.map (ev g))
    (fun i j => ⟨A i j - B i j, fun g => by simp⟩) h hy

end Mats

/-! ### Groups of matrices -/

section Grp
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- A group of invertible matrices. -/
structure MGrp (H : Set (Mat ι K)) : Prop where
  one : (1 : Mat ι K) ∈ H
  mul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H
  inv : ∀ a ∈ H, ∃ b ∈ H, a * b = 1

theorem mul_comm_one {a b : Mat ι K} (h : a * b = 1) : b * a = 1 := mul_eq_one_comm.1 h

theorem inv_unique {a b c : Mat ι K} (h : a * b = 1) (h' : a * c = 1) : b = c := by
  rw [← Matrix.one_mul c, ← mul_comm_one h, Matrix.mul_assoc, h', Matrix.mul_one]

theorem MGrp.nonempty {H : Set (Mat ι K)} (h : MGrp H) : H.Nonempty := ⟨1, h.one⟩

theorem MGrp.inter {H H' : Set (Mat ι K)} (h : MGrp H) (h' : MGrp H') : MGrp (H ∩ H') where
  one := ⟨h.one, h'.one⟩
  mul a ha b hb := ⟨h.mul a ha.1 b hb.1, h'.mul a ha.2 b hb.2⟩
  inv a ha := by
    obtain ⟨b, hb, e⟩ := h.inv a ha.1
    obtain ⟨c, hc, e'⟩ := h'.inv a ha.2
    exact ⟨b, ⟨hb, inv_unique e' e ▸ hc⟩, e⟩

/-- The closure of a group is a group, when inversion is polynomial on it. -/
theorem MGrp.cl {H : Set (Mat ι K)} (h : MGrp H) {inv : Mat ι K → Mat ι K} (hi : IsMMap inv)
    (hinv : ∀ a ∈ H, a * inv a = 1) : MGrp (mcl H) := by
  have h1 : ∀ a ∈ H, ∀ b ∈ mcl H, a * b ∈ mcl H := fun a ha b hb =>
    (isMMap_mulL a).cl (fun b hb => sub_mcl H (h.mul a ha b hb)) hb
  have hmem : ∀ a ∈ H, inv a ∈ H := fun a ha => by
    obtain ⟨b, hb, e⟩ := h.inv a ha
    rwa [inv_unique (hinv a ha) e]
  refine ⟨sub_mcl H h.one, fun a ha b hb =>
    (isMMap_mulR b).cl (fun a ha => h1 a ha b hb) ha, fun a ha =>
    ⟨inv a, hi.cl (fun a ha => sub_mcl H (hmem a ha)) ha, ?_⟩⟩
  obtain ⟨M, hM⟩ := hi
  have := mcl_eq' (S := H) (gen ι K * M) (cst 1) (fun g hg => by
    simp [Matrix.map_mul, hM, hinv g hg]) ha
  simpa [Matrix.map_mul, hM] using this

theorem not_mdim_mulL {a b : Mat ι K} (hab : a * b = 1) {S : Set (Mat ι K)} {d : ℕ}
    (h : ¬ MDim S d) : ¬ MDim ((a * ·) '' S) d := fun hd => h <| by
  have := (isMMap_mulL b).dim hd
  rwa [Set.image_image, show (fun x => b * (a * x)) = id from funext fun x => by
    rw [← Matrix.mul_assoc, mul_comm_one hab, Matrix.one_mul]; rfl, Set.image_id] at this

theorem not_mdim_mulR {a b : Mat ι K} (hab : a * b = 1) {S : Set (Mat ι K)} {d : ℕ}
    (h : ¬ MDim S d) : ¬ MDim ((· * a) '' S) d := fun hd => h <| by
  have := (isMMap_mulR b).dim hd
  rwa [Set.image_image, show (fun x => x * a * b) = id from funext fun x => by
    rw [Matrix.mul_assoc, hab, Matrix.mul_one]; rfl, Set.image_id] at this

end Grp

end

end ProductTheory
