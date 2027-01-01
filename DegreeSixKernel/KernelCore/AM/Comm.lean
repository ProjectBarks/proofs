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
public import DegreeSixKernel.KernelCore.AM.Split
public import DegreeSixKernel.KernelCore.AM.Real
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Commutators of elements of `Dˣ` close to `1`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain WithZero TensorProduct DegreeSixKernel KernelCore KernelCore.MN KernelCore.DT KernelCore.Ord KernelCore.Ap
open scoped commutatorElement

noncomputable section
section Abs
variable {H : Type} [Group H] {F : Subgroup H} [F.Normal]

/-- `a` commutes with `x` modulo `[F, F]`. -/
def CMod (F : Subgroup H) [F.Normal] (x a : H) : Prop :=
  Commute (QuotientGroup.mk' ⁅F, F⁆ x) (QuotientGroup.mk' ⁅F, F⁆ a)

theorem cmod_of_commute {x z a : H} (hz : z ∈ ⁅F, F⁆) (h : Commute (x * z) a) : CMod F x a := by
  have := h.map (QuotientGroup.mk' ⁅F, F⁆)
  have hz' : QuotientGroup.mk' ⁅F, F⁆ z = 1 := (QuotientGroup.eq_one_iff z).2 hz
  rwa [map_mul, hz', mul_one] at this

theorem cm_right {G : Type} [Group G] {X Y A : G} (h : Commute X A) : ⁅X, Y * A⁆ = ⁅X, Y⁆ := by
  simp only [commutatorElement_def]
  calc X * (Y * A) * X⁻¹ * (Y * A)⁻¹ = X * Y * (A * X⁻¹) * A⁻¹ * Y⁻¹ := by group
    _ = _ := by rw [← h.inv_left.eq]; group

theorem cm_left {G : Type} [Group G] {X Y B : G} (h : Commute Y B) : ⁅X * B, Y⁆ = ⁅X, Y⁆ := by
  simp only [commutatorElement_def]
  calc X * B * Y * (X * B)⁻¹ * Y⁻¹ = X * (B * Y) * B⁻¹ * X⁻¹ * Y⁻¹ := by group
    _ = _ := by rw [← h.eq]; group

theorem cm_mem_of_cmod {x y a b : H} (ha : CMod F x a) (hb : CMod F (y * a) b)
    (hx : x * b ∈ F) (hy : y * a ∈ F) : ⁅x, y⁆ ∈ ⁅F, F⁆ := by
  have h := (QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator hx hy)
  change QuotientGroup.mk' _ _ = 1 at h
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' _ _ = 1
  rw [map_commutatorElement, ← cm_right (show Commute _ _ from ha)]
  rw [map_commutatorElement, map_mul, cm_left (show Commute _ _ from hb)] at h
  exact h

end Abs

variable {Z : Setup} {S : Md} {k : ℕ}

variable (Z S k) in
/-- Elements of `Dˣ` that are `≡ 1` modulo level `k + 1`. -/
def U : Subgroup Z.Dˣ where
  carrier := {x | (S.F Z).nr (k + 1) x}
  one_mem' := (S.F Z).nr_one _
  mul_mem' := (S.F Z).nr_mul
  inv_mem' {x} h := by
    change (S.F Z).nr _ ((x⁻¹ : Z.Dˣ) : Z.D)
    rw [Units.val_inv_eq_inv_val]; exact (S.F Z).nr_inv h

/-- The underlying element. -/
abbrev uv (x : U Z S k) : Z.D := ((x : Z.Dˣ) : Z.D)

theorem uv_nr (x : U Z S k) : (S.F Z).nr (k + 1) (uv x) := x.2
theorem uv_ne (x : U Z S k) : uv x ≠ 0 := (x : Z.Dˣ).ne_zero
theorem uv_inj : Function.Injective (uv (Z := Z) (S := S) (k := k)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

/-- An element of `U`. -/
def mkU (x : Z.D) (h : (S.F Z).nr (k + 1) x) : U Z S k := ⟨Units.mk0 x ((S.F Z).ne h), h⟩

@[simp] theorem uv_mkU (x : Z.D) (h : (S.F Z).nr (k + 1) x) : uv (mkU x h) = x := rfl
@[simp] theorem uv_mul (x y : U Z S k) : uv (x * y) = uv x * uv y := rfl

variable (Z S k) in
/-- The reduced norm on `U`. -/
def νU : U Z S k →* ℚˣ := (Units.map nrdQ).comp (U Z S k).subtype

@[simp] theorem coe_νU (x : U Z S k) : (νU Z S k x : ℚ) = nrdQ (uv x) := rfl

variable (Z S k) in
/-- `[G ∩ U, G ∩ U]` inside `U`. -/
abbrev NU : Subgroup (U Z S k) := ⁅(νU Z S k).ker, (νU Z S k).ker⁆

variable (Z S k) in
/-- `[G ∩ U, G ∩ U]` inside `G`. -/
def NG : Subgroup Z.G := ((NU Z S k).map (U Z S k).subtype).comap (DegreeSixKernel.G Z.φ).subtype

/-- An element of `G` in `U`. -/
def ofG (g : Z.G) (h : (S.F Z).nr (k + 1) (val g)) : U Z S k := ⟨g, h⟩

theorem ofG_mem (g : Z.G) (h : (S.F Z).nr (k + 1) (val g)) : ofG g h ∈ (νU Z S k).ker :=
  Units.ext (nrdQ_val g)

theorem kills_NG : Kills S k (NG Z S k) := fun a b ha hb ↦
  ⟨_, Subgroup.commutator_mem_commutator (ofG_mem a ha) (ofG_mem b hb), rfl⟩

theorem NG_le {N : Subgroup Z.G} (hN : Kills S k N) : NG Z S k ≤ N := by
  rintro g ⟨u, hu, e⟩
  have : NU Z S k ≤ (N.map (DegreeSixKernel.G Z.φ).subtype).comap (U Z S k).subtype :=
    Subgroup.commutator_le.2 fun a ha b hb ↦
      ⟨⁅(⟨a, (mem_G_iff _).2 (congrArg Units.val ha)⟩ : Z.G),
        ⟨b, (mem_G_iff _).2 (congrArg Units.val hb)⟩⁆, hN _ _ a.2 b.2, rfl⟩
  obtain ⟨g', hg', e'⟩ := this hu
  rwa [← Subtype.ext (e'.trans e)]

theorem exists_of_NG {z : Z.G} (hz : z ∈ NG Z S k) : ∃ u ∈ NU Z S k, uv u = val z := by
  obtain ⟨u, hu, e⟩ := hz
  exact ⟨u, hu, congrArg Units.val e⟩

variable (Z S k) in
/-- Norms of elements commuting with `x` modulo `NU`. -/
def Att (x : U Z S k) : Subgroup ℚˣ :=
  ((Subgroup.centralizer {QuotientGroup.mk' (NU Z S k) x}).comap
    (QuotientGroup.mk' (NU Z S k))).map (νU Z S k)

theorem mem_Att {x : U Z S k} {c : ℚˣ} : c ∈ Att Z S k x ↔ ∃ a, CMod (νU Z S k).ker x a ∧ νU Z S k a = c := by
  simp only [Att, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
  exact exists_congr fun a ↦ and_congr_left' ⟨Commute.symm, Commute.symm⟩

theorem mem_Att_of {x : U Z S k} (a : Z.D) (ha : (S.F Z).nr (k + 1) a) {z : U Z S k}
    (hz : z ∈ NU Z S k) (hc : uv (x * z) * a = a * uv (x * z)) {c : ℚˣ} (e : nrdQ a = c) :
    c ∈ Att Z S k x :=
  mem_Att.2 ⟨mkU a ha, cmod_of_commute hz (uv_inj hc), Units.ext e⟩

theorem oracle_Att (hO : OrderApi Z) (hV : ∀ v, Z.Ram v → v ∈ S.V) (x : U Z S k) :
    OracleV S.m (Att Z S k x) := fun T hT ↦ by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_outside S.V
  refine (kills_NG (Z := Z) (S := S) (k := k)).oracle hO hV (uv_ne x) (insert v₀ T) (Finset.insert_nonempty _ _)
    (fun v hv ↦ (Finset.mem_insert.1 hv).elim (· ▸ hv₀) fun h ↦ mt S.abv.2 (hT v h)) (k + 1)
    fun z hz _ _ L _ _ f pb hL hy hsp ↦ ?_
  obtain ⟨b, hb⟩ := exists_nr_of_nr f S
  obtain ⟨u, hu, e⟩ := exists_of_NG hz
  refine ⟨L, inferInstance, inferInstance, pb, k + 1 + b,
    fun v hv ↦ hsp v (Finset.mem_insert_of_mem hv), fun a ha ↦ ?_⟩
  refine mem_Att_of _ (hb _ _ ha) hu ?_ (nrdQ_emb hL f _)
  rw [uv_mul, e, ← hy, ← map_mul, ← map_mul, mul_comm]

theorem pow_mem_Att (x : U Z S k) (c : ℚˣ) (hc : Nr S.m (k + 1) (c : ℚ)) :
    c ^ Z.n ∈ Att Z S k x := by
  have h : (S.F Z).nr (k + 1) (algebraMap ℚ Z.D c) := fun v hv ↦ by
    have := (sm_modV.1 hc v hv).smul1 (Z := Z)
    rwa [Algebra.smul_def, mul_one, map_sub, map_one] at this
  refine mem_Att_of _ h (one_mem _) (Algebra.commutes _ _).symm ?_
  rw [nrdQ_algebraMap, Units.val_pow_eq_pow_val]

/-- Some element commuting with `x` modulo `NU` has prescribed norm. -/
theorem exists_att (hO : OrderApi Z) (hV : ∀ v, Z.Ram v → v ∈ S.V) (k : ℕ) :
    ∃ j, ∀ x : U Z S k, ∀ c : ℚˣ, Nr S.m j (c : ℚ) → 0 < (c : ℚ) → c ∈ Att Z S k x :=
  (multinormV S.hm (n_ne Z) (k + 1)).imp fun _ h x c hc hp ↦
    h _ (oracle_Att hO hV x) (pow_mem_Att x) c hc (Or.inr hp)

theorem cm_mem_NU (hO : OrderApi Z) (hV : ∀ v, Z.Ram v → v ∈ S.V) (k : ℕ) :
    ∃ j, ∀ x y : U Z S k, (S.F Z).nr j (uv x) → (S.F Z).nr j (uv y) → ⁅x, y⁆ ∈ NU Z S k := by
  obtain ⟨j, hj⟩ := exists_att hO hV k
  refine ⟨j + 1, fun x y hx hy ↦ ?_⟩
  have inv : ∀ w : U Z S k, (S.F Z).nr (j + 1) (uv w) → Nr S.m j (((νU Z S k w)⁻¹ : ℚˣ) : ℚ) :=
    fun w hw ↦ by
      rw [Units.val_inv_eq_inv_val]
      exact ((nr_nrd S hw).inv (Nat.succ_ne_zero j)).mono (Nat.le_succ j)
  have pos : ∀ w : U Z S k, 0 < (((νU Z S k w)⁻¹ : ℚˣ) : ℚ) := fun w ↦ by
    rw [Units.val_inv_eq_inv_val]; exact inv_pos.2 (nrdQ_pos (uv_ne w))
  obtain ⟨a, ha, na⟩ := mem_Att.1 (hj x _ (inv y hy) (pos y))
  obtain ⟨b, hb, nb⟩ := mem_Att.1 (hj (y * a) _ (inv x hx) (pos x))
  exact cm_mem_of_cmod ha hb (by rw [MonoidHom.mem_ker, map_mul, nb, mul_inv_cancel])
    (by rw [MonoidHom.mem_ker, map_mul, na, mul_inv_cancel])

open Classical in
/-- The image of `x` in `U / [U, U]`. -/
def ab (x : Z.D) : Group.Abelianization (U Z S k) :=
  if h : (S.F Z).nr (k + 1) x then Group.Abelianization.of (mkU x h) else 1

theorem ab_eq (x : U Z S k) : ab (uv x) = Group.Abelianization.of x := by
  rw [ab, dif_pos (uv_nr x)]; exact congrArg _ (uv_inj rfl)

variable (Z S k) in
/-- The projection to `U / [U, U]`. -/
def homU : Hom (S.F Z) (Group.Abelianization (U Z S k)) where
  φ := ab
  k₀ := k
  mul {x y} hx hy := (ab_eq (mkU x hx * mkU y hy)).trans (by
    rw [map_mul, ← ab_eq, ← ab_eq]; rfl)

/-- A homomorphism to a commutative group killing every deep element of `G` that `N` contains. -/
theorem exists_hom (hO : OrderApi Z) (hV : ∀ v, Z.Ram v → v ∈ S.V) {N : Subgroup Z.G}
    (hN : Kills S k N) : ∃ (Q : Type) (_ : CommGroup Q) (H : Hom (S.F Z) Q),
      ∀ g : Z.G, (S.F Z).nr (H.k₀ + 1) (val g) → H.φ (val g) = 1 → g ∈ N := by
  obtain ⟨j, hj⟩ := cm_mem_NU hO hV k
  refine ⟨_, inferInstance, homU Z S (k + j), fun g hg h1 ↦ NG_le hN ?_⟩
  have h1' : Group.Abelianization.of (ofG g hg) = 1 := (ab_eq (ofG g hg)).symm.trans h1
  rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of] at h1'
  let ι : U Z S (k + j) →* U Z S k := Subgroup.inclusion fun x hx ↦
    (S.F Z).nr_mono (by omega) hx
  have : commutator (U Z S (k + j)) ≤ (NU Z S k).comap ι := Subgroup.commutator_le.2
    fun x _ y _ ↦ by
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact hj _ _ ((S.F Z).nr_mono (by omega) (uv_nr x)) ((S.F Z).nr_mono (by omega) (uv_nr y))
  exact ⟨_, this h1', rfl⟩

end
end KernelCore.AM
end
