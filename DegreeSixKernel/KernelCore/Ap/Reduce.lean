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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Strong approximation from openness and finiteness

An abstract form of Platonov's argument. `ι` indexes the finite places outside `S`, `Γ` is the
global group, `G v` the local group and `K v n` its congruence filtration. If the closure of the
global elements integral outside a finite set `V` is open and has finitely many double cosets
modulo `K_V`, and the local groups outside a finite set `B` have no proper finite-index
subgroups, then weak approximation on `B` gives strong approximation.
-/

set_option autoImplicit false

namespace KernelCore.Ap

/-- A global group mapping to a family of filtered local groups. -/
structure Sys (ι Γ : Type) [Group Γ] (G : ι → Type) [∀ v, Group (G v)] where
  f : ∀ v, Γ →* G v
  K : ∀ v, ℕ → Subgroup (G v)
  anti : ∀ v, Antitone (K v)
  /-- Conjugation is continuous at `1`. -/
  conj : ∀ v (g : G v) (n : ℕ), ∃ n', ∀ u ∈ K v n', g⁻¹ * u * g ∈ K v n
  /-- Global elements are integral almost everywhere. -/
  ae : ∀ x : Γ, {v | f v x ∉ K v 0}.Finite

/-- If finitely many right cosets of `Z` cover the image of `f`, the preimage has finite
index. -/
theorem finiteIndex_of_cover {G A : Type*} [Group G] [Group A] (f : G →* A) (Z : Subgroup A)
    {T : Set A} (hfin : T.Finite) (hT : ∀ g, ∃ t ∈ T, f g * t⁻¹ ∈ Z) :
    (Z.comap f).FiniteIndex := by
  let φ : G ⧸ Z.comap f → T := fun q => ⟨(hT q.out⁻¹).choose, (hT q.out⁻¹).choose_spec.1⟩
  have hφ : Function.Injective φ := by
    intro q r h
    have h1 := (hT q.out⁻¹).choose_spec.2
    have h2 := (hT r.out⁻¹).choose_spec.2
    have e : (hT q.out⁻¹).choose = (hT r.out⁻¹).choose := congrArg Subtype.val h
    rw [e] at h1
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq, Subgroup.mem_comap]
    simpa using mul_mem h1 (inv_mem h2)
  have := hfin.to_subtype
  have := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A common bound for finitely many thresholds. -/
theorem exists_common {ι : Type*} (V : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ v a b, a ≤ b → P v a → P v b) (h : ∀ v ∈ V, ∃ a, P v a) :
    ∃ a, ∀ v ∈ V, P v a := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v V _ ih =>
    obtain ⟨a, ha⟩ := h v (Finset.mem_insert_self v V)
    obtain ⟨b, hb⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    refine ⟨max a b, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hmono _ _ _ (le_max_left _ _) ha
    · exact hmono _ _ _ (le_max_right _ _) (hb w hw)

namespace Sys

variable {ι Γ : Type} [Group Γ] {G : ι → Type} [∀ v, Group (G v)] (X : Sys ι Γ G)

/-- Global elements integral outside `V`. -/
def ΓV (V : Finset ι) : Subgroup Γ where
  carrier := {x | ∀ v ∉ V, X.f v x ∈ X.K v 0}
  mul_mem' ha hb v hv := by rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)
  one_mem' v _ := by rw [map_one]; exact one_mem _
  inv_mem' ha v hv := by rw [map_inv]; exact inv_mem (ha v hv)

theorem mem_ΓV {V : Finset ι} {x : Γ} : x ∈ X.ΓV V ↔ ∀ v ∉ V, X.f v x ∈ X.K v 0 := Iff.rfl

/-- `x` and the global element `r` agree modulo level `n` on `V`. -/
def Close (V : Finset ι) (n : ℕ) (x : ∀ v, G v) (r : Γ) : Prop :=
  ∀ v ∈ V, (x v)⁻¹ * X.f v r ∈ X.K v n

/-- `x` lies in the closure of `ΓV V` on `V`. -/
def Near (V : Finset ι) (x : ∀ v, G v) : Prop := ∀ n, ∃ r ∈ X.ΓV V, X.Close V n x r

variable {X}

theorem Close.mono {V : Finset ι} {n n' : ℕ} {x : ∀ v, G v} {r : Γ} (h : X.Close V n' x r)
    (hn : n ≤ n') : X.Close V n x r := fun v hv => X.anti v hn (h v hv)

theorem exists_conj (V : Finset ι) (g : ∀ v, G v) (n : ℕ) :
    ∃ n', ∀ v ∈ V, ∀ u ∈ X.K v n', (g v)⁻¹ * u * g v ∈ X.K v n :=
  exists_common V (fun v n' => ∀ u ∈ X.K v n', (g v)⁻¹ * u * g v ∈ X.K v n)
    (fun v _ _ hab h u hu => h u (X.anti v hab hu)) fun v _ => X.conj v (g v) n

variable (X) in
/-- The closure of `ΓV V` on `V`, as a subgroup of the full product. -/
def Z (V : Finset ι) : Subgroup (∀ v, G v) where
  carrier := {x | X.Near V x}
  one_mem' n := ⟨1, one_mem _, fun v _ => by simp⟩
  mul_mem' {x y} hx hy n := by
    obtain ⟨n', hn'⟩ := exists_conj (X := X) V y n
    obtain ⟨r, hr, hrx⟩ := hx n'
    obtain ⟨s, hs, hsy⟩ := hy n
    refine ⟨r * s, mul_mem hr hs, fun v hv => ?_⟩
    have := mul_mem (hn' v hv _ (hrx v hv)) (hsy v hv)
    convert this using 1
    simp [mul_assoc]
  inv_mem' {x} hx n := by
    obtain ⟨n', hn'⟩ := exists_conj (X := X) V x⁻¹ n
    obtain ⟨r, hr, hrx⟩ := hx n'
    refine ⟨r⁻¹, inv_mem hr, fun v hv => ?_⟩
    have := hn' v hv _ (inv_mem (hrx v hv))
    convert this using 1
    simp [mul_assoc]

theorem mem_Z {V : Finset ι} {x : ∀ v, G v} : x ∈ X.Z V ↔ X.Near V x := Iff.rfl

theorem diag_mem_Z {V : Finset ι} {r : Γ} (hr : r ∈ X.ΓV V) : (fun v => X.f v r) ∈ X.Z V :=
  fun _ => ⟨r, hr, fun v _ => by simp⟩

variable (X)

/-- Openness of the closure. -/
def OpenAt (V : Finset ι) : Prop :=
  ∃ A, ∀ x : ∀ v, G v, (∀ v ∈ V, x v ∈ X.K v A) → X.Near V x

/-- Finitely many double cosets `Γ_V \ G_V / K_V`, given by a finite colouring: points of one
colour lie in one double coset. -/
def FinAt (V : Finset ι) : Prop :=
  ∃ (N : ℕ) (col : (∀ v, G v) → Fin N), ∀ x y, col x = col y →
    ∃ r ∈ X.ΓV V, ∀ v ∈ V, (X.f v r * x v)⁻¹ * y v ∈ X.K v 0

/-- Each level has finite index in `K v 0`. -/
def CompactK : Prop := ∀ v n, ∃ C : Finset (G v), ∀ g ∈ X.K v 0, ∃ c ∈ C, c⁻¹ * g ∈ X.K v n

/-- Strong approximation. -/
def Strong : Prop :=
  ∀ (T : Finset ι) (g : ∀ v, G v) (n : ℕ),
    ∃ x : Γ, X.Close T n g x ∧ ∀ v ∉ T, X.f v x ∈ X.K v 0

variable {X}

/-- A finite cover of `K_V` by right cosets of level `A`. -/
theorem exists_cover (hK : X.CompactK) (V : Finset ι) (A : ℕ) :
    ∃ C : Set (∀ v, G v), C.Finite ∧ ∀ x : ∀ v, G v, (∀ v ∈ V, x v ∈ X.K v 0) →
      ∃ c ∈ C, ∀ v ∈ V, x v * (c v)⁻¹ ∈ X.K v A := by
  classical
  choose C hC using fun v => hK v A
  let D : ∀ v : V, Set (G v) := fun v => (C v : Set (G v))
  let ext : (∀ v : V, G v) → ∀ v, G v := fun c v => if h : v ∈ V then (c ⟨v, h⟩)⁻¹ else 1
  refine ⟨ext '' Set.univ.pi D, (Set.Finite.pi (t := D) fun v => (C v).finite_toSet).image _,
    fun x hx => ?_⟩
  choose c hc hcx using fun v : V => hC v (x v)⁻¹ (inv_mem (hx v v.2))
  refine ⟨ext c, ⟨c, fun v _ => hc v, rfl⟩, fun v hv => ?_⟩
  simpa [ext, hv] using inv_mem (hcx ⟨v, hv⟩)

/-- The closure has finite index in every factor. -/
theorem finiteIndex_Z (hK : X.CompactK) {V : Finset ι} (hO : X.OpenAt V) (hF : X.FinAt V)
    {H : Type} [Group H] (φ : H →* ∀ v, G v) : ((X.Z V).comap φ).FiniteIndex := by
  classical
  obtain ⟨A, hA⟩ := hO
  obtain ⟨N, col, hcol⟩ := hF
  let rep : Fin N → ∀ v, G v := fun i => if h : ∃ x, col x = i then h.choose else 1
  have hrep : ∀ x, col (rep (col x)) = col x := fun x => by
    have h : ∃ y, col y = col x := ⟨x, rfl⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  choose A' hA' using fun i => exists_conj (X := X) V (rep i)⁻¹ A
  choose C hC hcov using fun i => exists_cover hK V (A' i)
  refine finiteIndex_of_cover φ (X.Z V)
    (T := ⋃ i, (fun c => rep i * c) '' C i)
    (Set.finite_iUnion fun i => (hC i).image _) fun g => ?_
  set i := col (φ g)
  obtain ⟨r, hr, hrx⟩ := hcol _ _ (hrep (φ g))
  let d : ∀ v, G v := fun v => X.f v r
  obtain ⟨c, hc, hcx⟩ := hcov i ((d * rep i)⁻¹ * φ g) hrx
  refine ⟨rep i * c, Set.mem_iUnion.2 ⟨i, c, hc, rfl⟩, ?_⟩
  have h1 : rep i * ((d * rep i)⁻¹ * φ g * c⁻¹) * (rep i)⁻¹ ∈ X.Z V := hA _ fun v hv => by
    simpa using hA' i v hv _ (hcx v hv)
  have h2 := mul_mem (diag_mem_Z hr) h1
  change d * _ ∈ _ at h2
  convert h2 using 1
  group

/-- A factor without proper finite-index subgroups lies in the closure. -/
theorem mem_Z_of_good [DecidableEq ι] (hK : X.CompactK) {V : Finset ι} (hO : X.OpenAt V)
    (hF : X.FinAt V) (B : Finset ι)
    (hB : ∀ v ∉ B, ∀ H : Subgroup (G v), H.FiniteIndex → H = ⊤)
    (x : ∀ v, G v) (hx : ∀ v ∈ B, x v = 1) : x ∈ X.Z V := by
  have key : ∀ W : Finset ι, (fun v => if v ∈ W then x v else 1) ∈ X.Z V := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact one_mem (X.Z V)
    | insert v W hvW ih =>
      have hv : Pi.mulSingle v (x v) ∈ X.Z V := by
        by_cases hvB : v ∈ B
        · rw [hx v hvB, Pi.mulSingle_one]; exact one_mem _
        · have := hB v hvB _ (finiteIndex_Z hK hO hF (MonoidHom.mulSingle G v))
          have hm : x v ∈ (X.Z V).comap (MonoidHom.mulSingle G v) := this ▸ Subgroup.mem_top _
          exact hm
      convert mul_mem hv ih using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvW]
      · simp [hw]
  intro n
  obtain ⟨r, hr, h⟩ := key V n
  exact ⟨r, hr, fun v hv => by simpa [hv] using h v hv⟩

/-- **Strong approximation** from openness, finiteness, weak approximation on `B` and the
absence of finite-index subgroups outside `B`. -/
theorem strong_of (hK : X.CompactK) (hOF : ∀ V, ∃ W, V ⊆ W ∧ X.OpenAt W ∧ X.FinAt W)
    (B : Finset ι) (hB : ∀ v ∉ B, ∀ H : Subgroup (G v), H.FiniteIndex → H = ⊤)
    (hW : ∀ (g : ∀ v, G v) (n : ℕ), ∃ a : Γ, X.Close B n g a) : X.Strong := by
  classical
  intro T g n
  let y : ∀ v, G v := fun v => if v ∈ T then g v else 1
  obtain ⟨a, ha⟩ := hW y n
  obtain ⟨V, hV, hO, hF⟩ := hOF (T ∪ B ∪ (X.ae a).toFinset)
  have haV : a ∈ X.ΓV V := fun v hv => by
    by_contra h
    exact hv (hV (Finset.mem_union_right _ ((X.ae a).mem_toFinset.2 h)))
  let z : ∀ v, G v := fun v => if v ∈ B then 1 else (X.f v a)⁻¹ * y v
  have hz : z ∈ X.Z V := mem_Z_of_good hK hO hF B hB z fun v hv => ite_eq_left hv
  obtain ⟨b, hb, hbz⟩ := hz n
  have hall : ∀ v ∈ V, (y v)⁻¹ * X.f v (a * b) ∈ X.K v n := fun v hv => by
    have h := hbz v hv
    rw [map_mul]
    by_cases hvB : v ∈ B
    · simp only [z, hvB, ite_true, inv_one, one_mul] at h
      simpa [mul_assoc] using mul_mem (ha v hvB) h
    · simpa [z, hvB, mul_assoc] using h
  refine ⟨a * b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [y, hv] using hall v (hV (by simp [hv]))
  · by_cases hvV : v ∈ V
    · simpa [y, hv] using X.anti v (Nat.zero_le n) (hall v hvV)
    · exact (X.mem_ΓV.1 (mul_mem haV hb)) v hvV

variable (X) in
/-- Weak approximation on every finite set. -/
def Weak : Prop := ∀ (V : Finset ι) (g : ∀ v, G v) (n : ℕ), ∃ a : Γ, X.Close V n g a

variable (X) in
/-- Openness, tested on global elements only. -/
def OpenG (V : Finset ι) : Prop :=
  ∃ A, ∀ g : Γ, (∀ v ∈ V, X.f v g ∈ X.K v A) → X.Near V fun v => X.f v g

variable (X) in
/-- Finiteness, tested on global elements in `P` only. -/
def FinG (P : Γ → Prop) (V : Finset ι) : Prop :=
  ∃ (N : ℕ) (col : Γ → Fin N), ∀ x y, P x → P y → col x = col y →
    ∃ r ∈ X.ΓV V, ∀ v ∈ V, X.f v ((r * x)⁻¹ * y) ∈ X.K v 0

theorem openAt_of (hW : X.Weak) {V : Finset ι} (h : X.OpenG V) : X.OpenAt V := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun x hx n => ?_⟩
  obtain ⟨g, hg⟩ := hW V x (max A n)
  obtain ⟨r, hr, hrg⟩ := hA g (fun v hv => by
    simpa using mul_mem (hx v hv) (hg.mono (le_max_left A n) v hv)) n
  exact ⟨r, hr, fun v hv => by
    simpa [mul_assoc] using mul_mem (hg.mono (le_max_right A n) v hv) (hrg v hv)⟩

theorem finAt_of {P : Γ → Prop} {V : Finset ι}
    (hP : ∀ x : ∀ v, G v, ∃ a, P a ∧ X.Close V 0 x a) (h : X.FinG P V) : X.FinAt V := by
  obtain ⟨N, col, hcol⟩ := h
  choose a haP ha using hP
  refine ⟨N, fun x => col (a x), fun x y hxy => ?_⟩
  obtain ⟨r, hr, h⟩ := hcol _ _ (haP x) (haP y) hxy
  refine ⟨r, hr, fun v hv => ?_⟩
  have := mul_mem (mul_mem (ha x v hv) (h v hv)) (inv_mem (ha y v hv))
  convert this using 1
  simp [mul_assoc]

/-- Strong approximation from global data and weak approximation. -/
theorem strong_of_global (hK : X.CompactK) (hW : X.Weak) {P : Γ → Prop}
    (hP : ∀ V (x : ∀ v, G v), ∃ a, P a ∧ X.Close V 0 x a)
    (hOF : ∀ V, ∃ W, V ⊆ W ∧ X.OpenG W ∧ X.FinG P W) (B : Finset ι)
    (hB : ∀ v ∉ B, ∀ H : Subgroup (G v), H.FiniteIndex → H = ⊤) : X.Strong :=
  strong_of hK (fun V => let ⟨W, h, hO, hF⟩ := hOF V
    ⟨W, h, openAt_of hW hO, finAt_of (hP W) hF⟩) B hB (hW B)

/-- Strong approximation passes to any family of congruence conditions `K'` that contains
deep levels everywhere and contains level `0` almost everywhere. -/
theorem Strong.transfer (h : X.Strong) (K' : ∀ v, ℕ → G v → Prop)
    (h1 : ∀ v n, ∃ n', ∀ g ∈ X.K v n', K' v n g) (B : Finset ι)
    (h0 : ∀ v ∉ B, ∀ g ∈ X.K v 0, K' v 0 g) (T : Finset ι) (g : ∀ v, G v) (n : ℕ) :
    ∃ x : Γ, (∀ v ∈ T, K' v n ((g v)⁻¹ * X.f v x)) ∧ ∀ v ∉ T, K' v 0 (X.f v x) := by
  classical
  choose n₁ hn₁ using fun v => h1 v n
  choose n₀ hn₀ using fun v => h1 v 0
  let y : ∀ v, G v := fun v => if v ∈ T then g v else 1
  obtain ⟨x, hx, hx'⟩ := h (T ∪ B) y (max ((T ∪ B).sup n₁) ((T ∪ B).sup n₀))
  refine ⟨x, fun v hv => hn₁ v _ ?_, fun v hv => ?_⟩
  · have hv' : v ∈ T ∪ B := Finset.mem_union_left _ hv
    simpa [y, hv] using X.anti v (le_max_of_le_left (Finset.le_sup (f := n₁) hv')) (hx v hv')
  · by_cases hvB : v ∈ B
    · have hv' : v ∈ T ∪ B := Finset.mem_union_right _ hvB
      refine hn₀ v _ ?_
      simpa [y, hv] using X.anti v (le_max_of_le_right (Finset.le_sup (f := n₀) hv')) (hx v hv')
    · exact h0 v hvB _ (hx' v (by simp [hv, hvB]))

end Sys

end KernelCore.Ap
end
