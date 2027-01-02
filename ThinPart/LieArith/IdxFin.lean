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

public import ThinPart.Shared.Split
public import ThinPart.LieArith.IsoIndex
public import ThinPart.LieArith.Overgroup

@[expose] public section

set_option linter.all false

/-!
# Finiteness of `[Δ : Γ]`
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Matrix ThinPart Shared NumberField Finset

noncomputable section

/-! ### Commensurable lattices -/

section Lat

variable {k : Type} [Field k] [NumberField k] {V W : Type} [AddCommGroup V] [Module k V]
  [Module (𝓞 k) V] [IsScalarTower (𝓞 k) k V] [AddCommGroup W] [Module k W]
  [Module (𝓞 k) W] [IsScalarTower (𝓞 k) k W]

theorem nat_smul_mem (L : Submodule (𝓞 k) V) (d : ℕ) {x : V} (hx : x ∈ L) : (d : k) • x ∈ L := by
  rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx d

theorem nat_smul_mem_mul (L : Submodule (𝓞 k) V) {d : ℕ} (e : ℕ) {x : V}
    (hx : (d : k) • x ∈ L) : ((d * e : ℕ) : k) • x ∈ L := by
  rw [Nat.cast_mul, mul_comm, mul_smul]; exact nat_smul_mem L e hx

/-- Some natural multiple of a scalar is integral. -/
theorem exists_nat_mul_int (a : k) : ∃ d : ℕ, 0 < d ∧ ∃ b : 𝓞 k, (b : k) = d * a := by
  obtain ⟨d, hd, h⟩ := exists_nat_smul_mem_intMat (k := k) (m := 1) (fun _ _ => a)
  exact ⟨d, hd, ⟨_, mem_intMat.1 h 0 0⟩, rfl⟩

/-- A common natural denominator for finitely many vectors. -/
theorem exists_nat_common {ι : Type*} (s : Finset ι) {P : ℕ → ι → Prop}
    (hmul : ∀ d e i, P d i → P (d * e) i) (h : ∀ i ∈ s, ∃ d, 0 < d ∧ P d i) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ∈ s, P d i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s hi ih =>
    obtain ⟨d, hd, h1⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨e, he, h2⟩ := h i (mem_insert_self _ _)
    refine ⟨d * e, by positivity, fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · rw [mul_comm]; exact hmul _ _ _ h2
    · exact hmul _ _ _ (h1 j hj)

/-- Every vector of the span of `L` has a natural multiple in `L`. -/
theorem exists_nat_smul_mem {L : Submodule (𝓞 k) V} {x : V}
    (hx : x ∈ Submodule.span k (L : Set V)) : ∃ d : ℕ, 0 < d ∧ (d : k) • x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨d, hd, h1⟩ := h1
    obtain ⟨e, he, h2⟩ := h2
    exact ⟨d * e, by positivity, by
      rw [smul_add]; exact add_mem (nat_smul_mem_mul L e h1) (mul_comm e d ▸ nat_smul_mem_mul L d h2)⟩
  | smul a x _ h =>
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨e, he, b, hb⟩ := exists_nat_mul_int a
    refine ⟨d * e, by positivity, ?_⟩
    have := L.smul_mem b h
    rw [← algebraMap_smul k b, show algebraMap (𝓞 k) k b = e * a from hb] at this
    convert this using 1
    push_cast; rw [smul_smul, smul_smul]; congr 1; ring

/-- A finitely generated module is carried into a full module up to a natural factor. -/
theorem exists_nat_map_le {L : Submodule (𝓞 k) V} {M : Submodule (𝓞 k) W} (hL : L.FG)
    (f : V →ₗ[k] W) (hM : ∀ x ∈ L, f x ∈ Submodule.span k (M : Set W)) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ L, (d : k) • f x ∈ M := by
  obtain ⟨s, rfl⟩ := hL
  obtain ⟨d, hd, h⟩ := exists_nat_common s (P := fun d x => (d : k) • f x ∈ M)
    (fun d e x => nat_smul_mem_mul M e) fun x hx =>
      exists_nat_smul_mem (hM x (Submodule.subset_span hx))
  refine ⟨d, hd, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, smul_add]; exact add_mem h1 h2
  | smul a x _ h =>
    rw [← algebraMap_smul k a, map_smul, smul_comm, algebraMap_smul]; exact M.smul_mem a h

theorem exists_nat_le {L M : Submodule (𝓞 k) V} (hL : L.FG)
    (hM : Submodule.span k (M : Set V) = ⊤) : ∃ d : ℕ, 0 < d ∧ ∀ x ∈ L, (d : k) • x ∈ M :=
  exists_nat_map_le hL LinearMap.id fun _ _ => hM ▸ Submodule.mem_top

end Lat

/-! ### Matrices with bounded denominators -/

section Mat

variable {k : Type} [Field k] [NumberField k] {D : ℕ}

theorem span_intMat : Submodule.span k ((intMat k D).toSubmodule : Set (Mat D k)) = ⊤ :=
  eq_top_iff.2 fun A _ => by
    obtain ⟨d, hd, h⟩ := exists_nat_smul_mem_intMat A
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hd.ne')).1 (Submodule.subset_span h)

/-- Matrices with denominator `d` fall into finitely many classes modulo `n`. -/
theorem exists_finite_code {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∃ (X : Type) (_ : Finite X) (f : Mat D k → X), ∀ A B : Mat D k,
      (d : k) • A ∈ intMat k D → (d : k) • B ∈ intMat k D → f A = f B →
        ∃ Z ∈ intMat k D, A - B = (n : k) • Z := by
  let M : 𝓞 k := ((d * n : ℕ) : 𝓞 k)
  have hM : M ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have : Finite (𝓞 k ⧸ Ideal.span {M}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using hM)
  classical
  let B : Mat D k → Mat D (𝓞 k) := fun A =>
    if h : (d : k) • A ∈ intMat k D then Matrix.of fun i j => ⟨_, mem_intMat.1 h i j⟩ else 0
  have hB : ∀ A : Mat D k, (d : k) • A ∈ intMat k D → ∀ i j,
      algebraMap (𝓞 k) k (B A i j) = d * A i j := fun A h i j => by
    simp only [B, dif_pos h]; rfl
  refine ⟨Fin D → Fin D → 𝓞 k ⧸ Ideal.span {M}, inferInstance,
    fun A i j => Ideal.Quotient.mk _ (B A i j), fun A A' h h' e => ?_⟩
  have hdiff : ∀ i j, ∃ z : 𝓞 k, z * M = B A i j - B A' i j := fun i j =>
    Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun (congrFun e i) j))
  choose z hz using hdiff
  refine ⟨Matrix.of fun i j => algebraMap (𝓞 k) k (z i j),
    mem_intMat.2 fun i j => (z i j).2, Matrix.ext fun i j => ?_⟩
  have := congrArg (algebraMap (𝓞 k) k) (hz i j)
  simp only [M, map_mul, map_sub, map_natCast, Nat.cast_mul] at this
  rw [hB A h, hB A' h'] at this
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 hd.ne' : (d : k) ≠ 0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
  linear_combination -this

/-- A group of automorphisms with bounded denominators meets the stabilizer of a full
lattice in finite index. -/
theorem finCov_latStab {c : Bracket D k} {L : Submodule (𝓞 k) (Vec D k)} (hL : L.FG)
    (hsp : Submodule.span k (L : Set (Vec D k)) = ⊤) (H : Subgroup (Mat D k)ˣ)
    (hH : H ≤ autGroup c) {d : ℕ} (hd : 0 < d)
    (hden : ∀ g ∈ H, (d : k) • (g : Mat D k) ∈ intMat k D) :
    FinCov (H : Set (Mat D k)ˣ) (latStab c L) := by
  -- a multiple of every integral matrix preserves `L`
  let E : Submodule (𝓞 k) (Mat D k) :=
    { carrier := {A | ∀ x ∈ L, A *ᵥ x ∈ L}
      zero_mem' := fun x _ => by simp
      add_mem' := fun h h' x hx => by rw [add_mulVec]; exact add_mem (h x hx) (h' x hx)
      smul_mem' := fun a A h x hx => by rw [smul_mulVec]; exact L.smul_mem a (h x hx) }
  have hE : Submodule.span k (E : Set (Mat D k)) = ⊤ := eq_top_iff.2 fun A _ => by
    obtain ⟨e, he, h⟩ := exists_nat_map_le hL (toLin' A) fun _ _ => hsp ▸ Submodule.mem_top
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 he.ne' : (e : k) ≠ 0)).1 (Submodule.subset_span ?_)
    exact fun x hx => by rw [smul_mulVec]; exact h x hx
  obtain ⟨e, he, hEe⟩ := exists_nat_le fg_intMat hE
  obtain ⟨X, _, f, hf⟩ := exists_finite_code (k := k) (D := D) hd (Nat.mul_pos hd he)
  have key : ∀ g ∈ H, ∀ h ∈ H, f g = f h → ∀ x ∈ L,
      ((h⁻¹ * g : (Mat D k)ˣ) : Mat D k) *ᵥ x ∈ L := fun g hg h hh efg x hx => by
    obtain ⟨Z, hZ, eZ⟩ := hf _ _ (hden g hg) (hden h hh) efg
    have h1 : ((h⁻¹ * g : (Mat D k)ˣ) : Mat D k) =
        1 + (e : k) • (((d : k) • ((h⁻¹ : (Mat D k)ˣ) : Mat D k)) * Z) := by
      rw [Units.val_mul, ← h.inv_mul, ← sub_eq_iff_eq_add', ← mul_sub, eZ, mul_smul_comm,
        smul_mul_assoc, smul_smul, Nat.cast_mul, mul_comm]
    rw [h1, add_mulVec, one_mulVec]
    exact add_mem hx (hEe _ ((intMat k D).mul_mem (hden _ (inv_mem hh)) hZ) x hx)
  refine FinCov.of_finite (fun g : (Mat D k)ˣ => f g) (Set.toFinite _) fun g hg h hh efg =>
    ⟨hH (mul_mem (inv_mem hh) hg), key g hg h hh efg, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact key h hh g hg efg.symm

/-- Automorphisms normalizing a full lattice of matrices have bounded denominators. -/
theorem exists_den_of_normalizes {c : Bracket D k} (hc : IsSemisimple c)
    {O : Submodule (𝓞 k) (Mat D k)} (hO : O.FG) (hsp : Submodule.span k (O : Set (Mat D k)) = ⊤) :
    ∃ d : ℕ, 0 < d ∧ ∀ g : (Mat D k)ˣ, PreservesBracket c (g : Mat D k) →
      (∀ A ∈ O, cju g A ∈ O) → (d : k) • (g : Mat D k) ∈ intMat k D := by
  obtain ⟨π, hπ⟩ := (adL c).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (ad_injective hc))
  have hπ' : ∀ x, π (ad c x) = x := LinearMap.congr_fun hπ
  obtain ⟨a, ha, h1⟩ := exists_nat_common (univ : Finset (Fin D))
    (P := fun d j => (d : k) • ad c (Pi.single j 1) ∈ O) (fun d e j => nat_smul_mem_mul O e)
    fun j _ => exists_nat_smul_mem (hsp ▸ Submodule.mem_top)
  let S : Submodule (𝓞 k) (Vec D k) := Submodule.span (𝓞 k) (Set.range (Pi.basisFun k (Fin D)))
  have hS : Submodule.span k (S : Set (Vec D k)) = ⊤ := by
    rw [Submodule.span_span_of_tower, Module.Basis.span_eq]
  have hSint : ∀ x ∈ S, ∀ i, IsIntegral ℤ (x i) := fun x hx i => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      by_cases h : i = j
      · subst h; simpa using isIntegral_one
      · simpa [h] using isIntegral_zero
    | zero => exact isIntegral_zero
    | add x y _ _ h1 h2 => exact h1.add h2
    | smul r x _ h => exact r.2.mul h
  obtain ⟨b, hb, h2⟩ := exists_nat_map_le hO π fun _ _ => hS ▸ Submodule.mem_top
  refine ⟨b * a, by positivity, fun g hg hgO => mem_intMat.2 fun i j => ?_⟩
  have := hSint _ (h2 _ (hgO _ (h1 j (mem_univ _)))) i
  rw [cju_smul, ← ad_mulVec_cju hg, map_smul, hπ', mulVec_single_one, smul_smul] at this
  simpa using this

end Mat

/-! ### The overgroup -/

variable {A : Amb} {P : Arith A} (r : Rat P)

/-- The automorphisms over `k` normalizing the order `𝓞 k [Γ]`. -/
def normK : Subgroup (Mat P.D P.k)ˣ where
  carrier := {a | PreservesBracket P.ck (a : Mat P.D P.k) ∧
    ∀ M, cju a M ∈ repLat r.σ ↔ M ∈ repLat r.σ}
  one_mem' := ⟨preserves_one, fun M => by simp [cju]⟩
  mul_mem' ha hb := ⟨preserves_mul ha.1 hb.1, fun M => by rw [cju_mul_left, ha.2, hb.2]⟩
  inv_mem' ha := ⟨preserves_inv ha.1, fun M => by rw [← ha.2, cju_cju_inv]⟩

theorem span_repLat : Submodule.span P.k (repLat r.σ : Set (Mat P.D P.k)) = ⊤ := by
  rw [repLat, Submodule.span_span_of_tower, r.span]

/-- The rational model of `Δ`. -/
def overK : r.over →* (Mat P.D P.k)ˣ :=
  (P.pr.liftHom A.adm.1 r.over.subtype fun g =>
    let ⟨a, ha⟩ := g.2; ⟨a, ha.1.2⟩).toHomUnits

theorem real_overK (g : r.over) : P.pr.real (overK r g) = mat (g : A.G) :=
  P.pr.real_liftHom A.adm.1 _ _ g

theorem overK_eq {g : r.over} {a : (Mat P.D P.k)ˣ} (h : P.pr.real a = mat (g : A.G)) :
    overK r g = a := Units.ext (P.pr.real_injective A.adm.1 ((real_overK r g).trans h.symm))

theorem overK_mem (g : r.over) : overK r g ∈ normK r := by
  obtain ⟨a, ha⟩ := g.2
  rw [overK_eq r ha.1.2]; exact ⟨ha.1.1, ha.2⟩

theorem overK_rat (γ : P.Γ) :
    (overK r ⟨γ, OrbitGeom.le_normz r γ.2⟩ : Mat P.D P.k) = r.σ γ :=
  P.pr.real_injective A.adm.1 ((real_overK r _).trans (r.real_eq γ).symm)

/-- Elements realized by the image of the congruence subgroup lie in `Γ`. -/
theorem mem_of_imgK {a : (Mat P.D P.k)ˣ} (ha : a ∈ imgK P.ρ (congF P.ρ P.N)) {g : A.G}
    (e : P.pr.real a = mat g) : g ∈ P.Γ := by
  obtain ⟨h, hh, hg⟩ := (mem_imgK_congF P.faithful).1 ha
  exact P.contains h hh a hg g (e ▸ P.pr.real_mulVec a)

theorem finCov_normK :
    FinCov (normK r : Set (Mat P.D P.k)ˣ) (imgK P.ρ (congF P.ρ P.N)) := by
  obtain ⟨d, hd, h⟩ := exists_den_of_normalizes P.simple.2.1 (fg_repLat r.integral r.span)
    (span_repLat r)
  exact (finCov_latStab (fg_congLat P.faithful.1) span_congLat (normK r) (fun _ h => h.1) hd
    fun g hg => h g hg.1 fun M => (hg.2 M).2).trans
    ((finCov_congK P.simple.2.1 P.faithful P.N_pos).mono (fun _ h => h.2) le_rfl)

theorem relIndex_ne_zero_of_finCov {G H : Type*} [Group G] [Group H] {A Γ : Subgroup G}
    (f : A →* H) {S : Set H} {N : Subgroup H} (h : FinCov S N) (hS : ∀ g, f g ∈ S)
    (hN : ∀ g : A, f g ∈ N → (g : G) ∈ Γ) : Γ.relIndex A ≠ 0 := by
  obtain ⟨T, hT⟩ := h.comap f
  have : FinCov (A : Set G) Γ := ⟨T.map (Function.Embedding.subtype _), fun g hg =>
    let ⟨t, ht, h⟩ := hT ⟨g, hg⟩ (hS _); ⟨t, mem_map_of_mem _ ht, hN (t⁻¹ * ⟨g, hg⟩) h⟩⟩
  exact this.finiteIndex.index_ne_zero

/-- **`[Δ : Γ]` is finite.** -/
theorem idx_ne_zero : r.idx ≠ 0 :=
  relIndex_ne_zero_of_finCov (overK r) (finCov_normK r) (overK_mem r)
    fun g h => mem_of_imgK h (real_overK r g)

end

end LieArith
