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

public import ThinPart.LieArith.Descent

@[expose] public section

set_option linter.all false

/-!
# The image of a congruence subgroup has finite index in the integral automorphisms
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart NumberField

noncomputable section

variable {k : Type} [Field k] [NumberField k] {D m : ℕ} {c : Bracket D k}
  {ρ : Vec D k →ₗ[k] Mat m k}

theorem up_mul (A B : Mat m k) : up (A * B) = up A * up B := Matrix.map_mul

/-- Extension of scalars on invertible matrices. -/
def upU : (Mat D k)ˣ →* GLF k D :=
  Units.map ((algebraMap k (AlgebraicClosure k)).mapMatrix (m := Fin D)).toMonoidHom

theorem coe_upU (g : (Mat D k)ˣ) : (upU g : MF k D) = up (g : Mat D k) := rfl

theorem upU_injective : Function.Injective (upU (k := k) (D := D)) := fun _ _ h =>
  Units.ext (up_injective (congrArg Units.val h))

/-- Automorphisms preserving a lattice. -/
def latStab (c : Bracket D k) (L : Submodule (𝓞 k) (Vec D k)) : Subgroup (Mat D k)ˣ where
  carrier := {g | g ∈ autGroup c ∧ (∀ x ∈ L, (g : Mat D k) *ᵥ x ∈ L) ∧
    ∀ x ∈ L, ((g⁻¹ : (Mat D k)ˣ) : Mat D k) *ᵥ x ∈ L}
  one_mem' := ⟨one_mem _, by simp, by simp⟩
  mul_mem' := by
    rintro g h ⟨g1, g2, g3⟩ ⟨h1, h2, h3⟩
    refine ⟨mul_mem g1 h1, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec]; exact g2 _ (h2 x hx)
    · rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]; exact h3 _ (g3 x hx)
  inv_mem' := fun ⟨g1, g2, g3⟩ => ⟨inv_mem g1, g3, by rwa [inv_inv]⟩

variable (ρ) in
/-- The image of `coverGroup ρ` in the automorphisms over `k`. -/
def liftK : Subgroup (Mat D k)ˣ := (liftGroup ρ).comap upU


theorem FinCov.comap {G H : Type*} [Group G] [Group H] (f : G →* H) {S : Set H}
    {N : Subgroup H} (h : FinCov S N) : FinCov (f ⁻¹' S) (N.comap f) := by
  classical
  obtain ⟨T, hT⟩ := h
  have hex : ∀ t, ∃ r : G, (∃ s, t⁻¹ * f s ∈ N) → t⁻¹ * f r ∈ N := fun t => by
    by_cases h : ∃ s, t⁻¹ * f s ∈ N
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose r hr using hex
  refine ⟨T.image r, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := hT _ hs
  refine ⟨r t, mem_image_of_mem _ ht, ?_⟩
  have := N.mul_mem (N.inv_mem (hr t ⟨s, h⟩)) h
  rw [Subgroup.mem_comap, map_mul, map_inv]
  simpa [mul_assoc] using this

theorem FinCov.trans' {G : Type*} [Group G] {A B N : Subgroup G} (h1 : FinCov (A : Set G) B)
    {S : Set G} (h2 : FinCov S N) (hS : ∀ g ∈ A, g ∈ B → g ∈ S) : FinCov (A : Set G) N :=
  h1.trans (h2.mono (fun g hg => hS g hg.1 hg.2) le_rfl)

theorem finCov_liftK (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    FinCov (autGroup c : Set (Mat D k)ˣ) (liftK ρ) :=
  ((finCov_liftGroup hc hρ).comap upU).mono (fun _ hg => preserves_map _ hg) le_rfl

/-! ### The integral envelope -/

variable (ρ) in
/-- Products of images of lattice vectors. -/
def intEnv : Submonoid (Mat m k) := Submonoid.closure (ρ '' congLat ρ)

theorem intEnv_le : ∀ W ∈ intEnv ρ, W ∈ intMat k m := fun W hW => by
  induction hW using Submonoid.closure_induction with
  | mem W hW => obtain ⟨x, hx, rfl⟩ := hW; exact hx
  | one => exact one_mem _
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

theorem exists_nat_smul_mem_congLat (x : Vec D k) :
    ∃ d : ℕ, 0 < d ∧ (d : k) • x ∈ congLat ρ := by
  obtain ⟨d, hd, h⟩ := exists_nat_smul_mem_intMat (ρ x)
  exact ⟨d, hd, by rw [mem_congLat, map_smul]; exact h⟩

theorem env_le_envF {Y : MF k m} (hY : Y ∈ Algebra.adjoin (AlgebraicClosure k) (gens ρ)) :
    Y ∈ envF (intEnv ρ : Set (Mat m k)) := by
  let ι : Mat m k →* MF k m := ((algebraMap k (AlgebraicClosure k)).mapMatrix).toMonoidHom
  have : Algebra.adjoin (AlgebraicClosure k) (gens ρ) ≤
      Algebra.adjoin _ (ι '' (ρ '' congLat ρ)) := Algebra.adjoin_le <| by
    rintro _ ⟨x, rfl⟩
    rw [extL_apply, extendRep]
    refine sum_mem fun i _ => Subalgebra.smul_mem _ ?_ _
    obtain ⟨d, hd, h⟩ := exists_nat_smul_mem_congLat (ρ := ρ) (Pi.single i 1)
    have h1 : ι (ρ ((d : k) • Pi.single i 1)) ∈ Algebra.adjoin (AlgebraicClosure k)
        (ι '' (ρ '' congLat ρ)) := Algebra.subset_adjoin ⟨_, ⟨_, h, rfl⟩, rfl⟩
    have h2 : ι (ρ ((d : k) • Pi.single i 1)) = (d : AlgebraicClosure k) •
        up (ρ (Pi.single i 1)) := by
      rw [map_smul]; ext a b; simp [ι]
    rw [h2] at h1
    have := Subalgebra.smul_mem _ h1 (d : AlgebraicClosure k)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd.ne'), one_smul] at this
  have h := this hY
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.map_mclosure] at h
  exact h

theorem envF_le_env {Y : MF k m} (hY : Y ∈ envF (intEnv ρ : Set (Mat m k))) :
    Y ∈ Algebra.adjoin (AlgebraicClosure k) (gens ρ) := by
  refine (Submodule.span_le (p := (Algebra.adjoin (AlgebraicClosure k)
    (gens ρ)).toSubmodule)).2 ?_ hY
  rintro _ ⟨W, hW, rfl⟩
  rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    obtain ⟨x, -, rfl⟩ := hW
    change (ρ x).map _ ∈ _
    rw [← extL_comp]; exact extL_mem_gens _
  | one => rw [up, Matrix.map_one _ (map_zero _) (map_one _)]; exact one_mem _
  | mul _ _ _ _ h1 h2 => rw [up, Matrix.map_mul]; exact mul_mem h1 h2

theorem Acts.conjInt {u : GLF k m} {g : Mat D k} (h : Acts ρ u (up g))
    (hg : ∀ x ∈ congLat ρ, g *ᵥ x ∈ congLat ρ) :
    ∀ W ∈ intEnv ρ, ∃ W' ∈ intEnv ρ, cju u (up W) = up W' := fun W hW => by
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    obtain ⟨x, hx, rfl⟩ := hW
    refine ⟨_, Submonoid.subset_closure ⟨_, hg x hx, rfl⟩, ?_⟩
    rw [up, up, ← extL_comp, ← extL_comp, ← h]
    congr 1
    exact funext fun i => ((algebraMap k _).map_mulVec _ _ i).symm
  | one => exact ⟨1, one_mem _, by rw [up, Matrix.map_one _ (map_zero _) (map_one _), cju_one]⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨A, hA, e⟩ := h1
    obtain ⟨B, hB, e'⟩ := h2
    exact ⟨A * B, mul_mem hA hB, by rw [up, up, Matrix.map_mul, Matrix.map_mul, cju_mul, e, e']⟩

/-! ### Subgroups of the cover -/

/-- `u` comes from a matrix over `k`. -/
def IsRat (u : GLF k m) : Prop := ∃ B : Mat m k, (u : MF k m) = up B

theorem IsRat.mul {u v : GLF k m} (hu : IsRat u) (hv : IsRat v) : IsRat (u * v) :=
  let ⟨A, e⟩ := hu; let ⟨B, e'⟩ := hv; ⟨A * B, by rw [Units.val_mul, e, e', up_mul]⟩

theorem IsRat.inv {u : GLF k m} (hu : IsRat u) : IsRat u⁻¹ := by
  obtain ⟨A, e⟩ := hu
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have := (isUnit_iff_isUnit_det _).1 u.isUnit
    rw [e, up, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at this
    exact not_isUnit_zero this
  refine ⟨A⁻¹, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [e, up, up, ← Matrix.map_mul, mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero _)
    (map_one _)]

variable (ρ) in
/-- The `k`-points of the cover. -/
def ratF : Subgroup (GLF k m) where
  carrier := {u | u ∈ coverGroup ρ ∧ IsRat u}
  one_mem' := ⟨one_mem _, 1, by rw [up, Matrix.map_one _ (map_zero _) (map_one _)]; rfl⟩
  mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, h.2.mul h'.2⟩
  inv_mem' := fun h => ⟨inv_mem h.1, h.2.inv⟩

/-- `A ≡ 1` modulo `N`. -/
def OneMod (N : ℕ) (A : Mat m k) : Prop := ∃ B ∈ intMat k m, A - 1 = (N : k) • B

theorem oneMod_iff {N : ℕ} {A : Mat m k} :
    OneMod N A ↔ ∀ i j, ∃ a : 𝓞 k, (A - 1 : Mat m k) i j = (N : k) * (a : k) := by
  constructor
  · rintro ⟨B, hB, e⟩ i j
    exact ⟨⟨B i j, mem_intMat.1 hB i j⟩, by rw [e]; rfl⟩
  · intro h
    choose a ha using h
    exact ⟨Matrix.of fun i j => (a i j : k), mem_intMat.2 fun i j => (a i j).2,
      Matrix.ext ha⟩

theorem OneMod.mem {N : ℕ} {A : Mat m k} (h : OneMod N A) : A ∈ intMat k m := by
  obtain ⟨B, hB, e⟩ := h
  rw [sub_eq_iff_eq_add.1 e]
  exact add_mem (by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hB N) (one_mem _)

theorem OneMod.mul {N : ℕ} {A A' : Mat m k} (h : OneMod N A) (h' : OneMod N A') :
    OneMod N (A * A') := by
  obtain ⟨B', hB', e'⟩ := h'
  obtain ⟨B, hB, e⟩ := id h
  refine ⟨B + A * B', add_mem hB (mul_mem h.mem hB'), ?_⟩
  rw [smul_add, ← e, ← mul_smul_comm, ← e', mul_sub, mul_one]; abel

theorem OneMod.inv {N : ℕ} {A A' : Mat m k} (h : OneMod N A) (h' : A' ∈ intMat k m)
    (e' : A' * A = 1) : OneMod N A' := by
  obtain ⟨B, hB, e⟩ := h
  refine ⟨-(A' * B), neg_mem (mul_mem h' hB), ?_⟩
  rw [smul_neg, ← mul_smul_comm, ← e, mul_sub, e', mul_one, neg_sub]

variable (ρ) in
/-- The congruence subgroup inside the cover. -/
def congF (N : ℕ) : Subgroup (GLF k m) where
  carrier := {u | u ∈ coverGroup ρ ∧ ∃ A : Mat m k, (u : MF k m) = up A ∧ OneMod N A}
  one_mem' := ⟨one_mem _, 1, by rw [up, Matrix.map_one _ (map_zero _) (map_one _)]; rfl,
    0, zero_mem _, by simp⟩
  mul_mem' := by
    rintro u v ⟨hu, A, e, h⟩ ⟨hv, B, e', h'⟩
    exact ⟨mul_mem hu hv, A * B, by rw [Units.val_mul, e, e', up_mul], h.mul h'⟩
  inv_mem' := by
    rintro u ⟨hu, A, e, h⟩
    obtain ⟨-, B, hB, -, e'⟩ := exists_intMat_of_mem_congruenceSet (ρ := ρ) (N := N)
      ⟨⟨u, hu, e⟩, oneMod_iff.1 h⟩
    refine ⟨inv_mem hu, B, Units.inv_eq_of_mul_eq_one_left ?_, h.inv hB e'⟩
    rw [e, up, up, ← Matrix.map_mul, e', Matrix.map_one _ (map_zero _) (map_one _)]


/-- Elements of `ratF ρ` with bounded denominators fall into finitely many classes modulo
`congF ρ N`. -/
theorem finCov_congF {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {T : Set (GLF k m)}
    (hT : ∀ u ∈ T, u ∈ ratF ρ ∧ ∀ i j, Den d ((u : MF k m) i j))
    (hinv : ∀ u ∈ T, u⁻¹ ∈ T) : FinCov T (congF ρ N) := by
  classical
  let M : 𝓞 k := ((d * d * N : ℕ) : 𝓞 k)
  have hM : M ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have : Finite (𝓞 k ⧸ Ideal.span {M}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using hM)
  have hrep : ∀ u ∈ T, ∃ (A : Mat m k) (B : Mat m (𝓞 k)), (u : MF k m) = up A ∧
      ∀ i j, algebraMap (𝓞 k) k (B i j) = d * A i j := fun u hu => by
    obtain ⟨⟨-, A, e⟩, h⟩ := hT u hu
    rw [e] at h
    exact ⟨A, Matrix.of fun i j => ⟨_, den_algebraMap_iff.1 (h i j)⟩, e, fun _ _ => rfl⟩
  choose! A B hA hB using hrep
  refine FinCov.of_finite (fun u => (B u).map (Ideal.Quotient.mk (Ideal.span {M})))
    (Set.toFinite _) fun u hu v hv e => ?_
  have hdiff : ∀ i j, ∃ z : 𝓞 k, z * M = B u i j - B v i j := fun i j =>
    Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun (congrFun e i) j))
  choose z hz using hdiff
  let Z : Mat m k := Matrix.of fun i j => algebraMap (𝓞 k) k (z i j)
  have hZ : Z ∈ intMat k m := mem_intMat.2 fun i j => (z i j).2
  have hd0 : (d : k) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hdiff' : A u - A v = ((d : k) * N) • Z := Matrix.ext fun i j => by
    have := congrArg (algebraMap (𝓞 k) k) (hz i j)
    simp only [M, map_mul, map_sub, map_natCast, Nat.cast_mul] at this
    rw [hB u hu, hB v hv] at this
    apply mul_left_cancel₀ hd0
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Z, of_apply]
    linear_combination -this
  have hv' := hinv v hv
  have h1 : A v⁻¹ * A v = 1 := up_injective (by
    change (A v⁻¹ * A v).map _ = (1 : Mat m k).map _
    rw [Matrix.map_mul, ← up, ← up, ← hA _ hv', ← hA v hv, Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _)])
  have h3 : (d : k) • A v⁻¹ ∈ intMat k m := mem_intMat.2 fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, ← hB _ hv']; exact (B v⁻¹ i j).2
  refine ⟨mul_mem (inv_mem (hT v hv).1.1) (hT u hu).1.1, A v⁻¹ * A u,
    by rw [Units.val_mul, hA _ hv', hA u hu, up_mul], _, mul_mem h3 hZ, ?_⟩
  rw [← h1, ← mul_sub, hdiff', mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (N : k)]


/-! ### The main theorem -/

variable (ρ) in
/-- The adjoint image of a subgroup of the cover. -/
def imgK (H : Subgroup (GLF k m)) : Subgroup (Mat D k)ˣ where
  carrier := {g | ∃ u ∈ H, Acts ρ u (upU g)}
  one_mem' := ⟨1, one_mem _, by rw [map_one]; exact Acts.one⟩
  mul_mem' := fun ⟨u, hu, h⟩ ⟨v, hv, h'⟩ => ⟨u * v, mul_mem hu hv, by
    rw [map_mul]; exact h.mul h'⟩
  inv_mem' := fun ⟨u, hu, h⟩ => ⟨u⁻¹, inv_mem hu, by rw [map_inv]; exact h.inv⟩

theorem mem_imgK_congF (hρ : IsFaithfulRep c ρ) {N : ℕ} {g : (Mat D k)ˣ} :
    g ∈ imgK ρ (congF ρ N) ↔ ∃ h ∈ congruenceSet ρ N, IsAdjointImage ρ h g := by
  constructor
  · rintro ⟨u, ⟨hu, A, e, h⟩, hg⟩
    obtain ⟨g', hg', -⟩ := exists_isAdjointImage hρ hu e
    obtain rfl := upU_injective (Units.ext (hg.unique hρ.1 (acts_of_isAdjointImage e hg')))
    exact ⟨A, ⟨⟨u, hu, e⟩, oneMod_iff.1 h⟩, hg'⟩
  · rintro ⟨A, ⟨⟨u, hu, e⟩, h⟩, hg⟩
    exact ⟨u, ⟨hu, A, e, oneMod_iff.2 h⟩, acts_of_isAdjointImage e hg⟩

theorem imgK_congF_le {N : ℕ} (hρ : IsFaithfulRep c ρ) :
    imgK ρ (congF ρ N) ≤ latStab c (congLat ρ) := fun g hg => by
  obtain ⟨A, hA, h⟩ := (mem_imgK_congF hρ).1 hg
  obtain ⟨B, hB, h'⟩ := (mem_imgK_congF hρ).1 (inv_mem hg)
  exact ⟨(preserves_of_isAdjointImage hρ hA h).2, fun x hx => mulVec_mem_congLat hA h hx,
    fun x hx => mulVec_mem_congLat hB h' hx⟩

variable (c ρ) in
/-- Lifts of integral automorphisms. -/
def goodLifts : Subgroup (GLF k m) where
  carrier := {u | u ∈ coverGroup ρ ∧ ∃ g ∈ latStab c (congLat ρ), Acts ρ u (upU g)}
  one_mem' := ⟨one_mem _, 1, one_mem _, by rw [map_one]; exact Acts.one⟩
  mul_mem' := fun ⟨hu, g, hg, h⟩ ⟨hv, g', hg', h'⟩ => ⟨mul_mem hu hv, g * g', mul_mem hg hg',
    by rw [map_mul]; exact h.mul h'⟩
  inv_mem' := fun ⟨hu, g, hg, h⟩ => ⟨inv_mem hu, g⁻¹, inv_mem hg, by rw [map_inv]; exact h.inv⟩

theorem exists_ctrl_goodLifts (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    ∃ (C : Set (AlgebraicClosure k)) (d : ℕ), C.Finite ∧ 0 < d ∧ ∀ u ∈ goodLifts c ρ,
      ∀ a b, (u : MF k m) a b ∈ IntermediateField.adjoin k C ∧ Den d ((u : MF k m) a b) := by
  obtain ⟨q, f, hf, hg⟩ := exists_frames_cover hc hρ
  refine exists_ctrl_lifts (O := (intEnv ρ : Set (Mat m k))) hf
    (fun i Y hY => (hg i).pres' (envF_le_env hY))
    (fun i M => let ⟨Y, hY, e⟩ := (hg i).surj M; ⟨Y, env_le_envF hY, e⟩) ?_
  rintro u ⟨hu, g, hg', h⟩
  exact ⟨fun W hW => let ⟨W', hW', e⟩ := h.conjInt hg'.2.1 W hW; ⟨W', mem_intMat.1
    (intEnv_le W' hW'), e⟩, env_le_envF (mem_env_of_mem_coverGroup hu),
    env_le_envF (mem_env_of_mem_coverGroup (inv_mem hu)),
    fun i => det_blk_of_mem_coverGroup (hg i) hu⟩

theorem finCov_goodLifts_ratF (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    FinCov (goodLifts c ρ : Set (GLF k m)) (ratF ρ) := by
  obtain ⟨C, d, hC, -, h⟩ := exists_ctrl_goodLifts hc hρ
  refine finCov_of_cocycle hC (finite_center hc hρ) (fun u hu i j => (h u hu i j).1) ?_
    fun u hu v hv hr => ⟨mul_mem (inv_mem hv.1) hu.1, hr⟩
  rintro u ⟨hu, g, -, hg⟩ σ
  refine ⟨mul_mem (galU_mem σ hu) (inv_mem hu), ?_⟩
  have := (hg.gal σ).mul hg.inv
  rwa [show up (g : Mat D k) * ((upU g)⁻¹ : GLF k D) = 1 from (upU g).mul_inv] at this

theorem finCov_goodLifts (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) {N : ℕ} (hN : 0 < N) :
    FinCov (goodLifts c ρ : Set (GLF k m)) (congF ρ N) := by
  obtain ⟨C, d, -, hd, h⟩ := exists_ctrl_goodLifts hc hρ
  exact (finCov_goodLifts_ratF hc hρ).trans (finCov_congF hd hN
    (fun u hu => ⟨hu.2, fun i j => (h u hu.1 i j).2⟩) fun u hu => inv_mem hu)

theorem finCov_imgK {H : Subgroup (GLF k m)}
    (h : FinCov (goodLifts c ρ : Set (GLF k m)) H) :
    FinCov ((latStab c (congLat ρ) ⊓ liftK ρ : Subgroup _) : Set (Mat D k)ˣ) (imgK ρ H) := by
  classical
  obtain ⟨T, hT, hcov⟩ := h.inside
  choose! g _ hg using fun t (ht : t ∈ T) => (hT t ht).2
  refine ⟨T.image g, ?_⟩
  rintro s ⟨hs, u, hu, hus⟩
  obtain ⟨t, ht, htu⟩ := hcov u ⟨hu, s, hs, hus⟩
  refine ⟨g t, mem_image_of_mem _ ht, t⁻¹ * u, htu, ?_⟩
  rw [map_mul, map_inv]
  exact (hg t ht).inv.mul hus

/-- **The image of the `k`-points of the cover has finite index in the integral
automorphisms.** -/
theorem finCov_ratK (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    FinCov (latStab c (congLat ρ) : Set (Mat D k)ˣ) (imgK ρ (ratF ρ)) :=
  ((finCov_liftK hc hρ).mono (fun _ h => And.left h) le_rfl).trans
    (finCov_imgK (finCov_goodLifts_ratF hc hρ))

/-- **The image of a congruence subgroup has finite index in the integral automorphisms.** -/
theorem finCov_congK (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) {N : ℕ} (hN : 0 < N) :
    FinCov (latStab c (congLat ρ) : Set (Mat D k)ˣ) (imgK ρ (congF ρ N)) :=
  ((finCov_liftK hc hρ).mono (fun _ h => And.left h) le_rfl).trans
    (finCov_imgK (finCov_goodLifts hc hρ hN))

end

end LieArith
