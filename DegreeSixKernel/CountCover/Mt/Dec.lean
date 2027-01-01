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
public import DegreeSixKernel.CountCover.Mt.LCov
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Decomposition of the central extension over the places

The commutator pairing on `G(𝔸_f)` is the sum of the local pairings. If the extension
splits at every good place, the local splittings glue, and comparing the result with the
global splitting gives a contradiction by `SemiAbOn`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

noncomputable section

namespace CountCover.Mt

open DegreeSixKernel KernelCore KernelCore.Ord
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- `a` with its component at `v` removed. -/
def cut (v : Place) (a : X.A) : X.A := (X.incl v (X.comp v a))⁻¹ * a

theorem incl_mul_cut (v : Place) (a : X.A) : X.incl v (X.comp v a) * cut v a = a :=
  mul_inv_cancel_left _ _

theorem comp_cut (v : Place) (a : X.A) : X.comp v (cut v a) = 1 := by
  rw [cut, map_mul, map_inv, X.comp_incl, inv_mul_cancel]

theorem comp_cut_ne {v w : Place} (h : w ≠ v) (a : X.A) : X.comp w (cut v a) = X.comp w a := by
  rw [cut, map_mul, map_inv, X.comp_incl_ne v w h, inv_one, one_mul]

theorem commute_cut {v : Place} {a b : X.A} (h : Commute a b) :
    Commute (cut v a) (cut v b) := by
  refine X.ext _ _ fun w => ?_
  by_cases hw : w = v
  · subst hw; simp [comp_cut]
  · simp only [map_mul, comp_cut_ne hw]; rw [← map_mul, ← map_mul, h.eq]

theorem finite_not_inK (g : Z.G) (X : Completion Z) :
    {v : Place | ¬ Z.InK v 0 (Z.toLoc v g)}.Finite := by
  have := (X.range fun v => X.comp v (X.θ (X.ι g))).1 ⟨_, fun _ => rfl⟩
  simpa only [X.θ_ι] using this

/-- A level of depth at least `m` on `V`. -/
theorem exists_level (V : Finset Place) (m : ℕ) :
    ∃ l : ℕ, l ≠ 0 ∧ ∀ v ∈ V, m ≤ ordN v l :=
  ⟨(∏ v ∈ V, nv v ^ m), Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (nv_ne_zero v),
    fun v hv => by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v => nv v ^ m) hv
      have h0 : (∏ v ∈ V, nv v ^ m) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (nv_ne_zero v)
      rw [hc] at h0 ⊢
      rw [ordN_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
      exact (le_ordN_nv_pow v m).trans (Nat.le_add_right _ _)⟩

namespace PQ

variable (P : PQ X q)

/-- The bad places: ramified, or dividing `lev` or `q`. -/
def Bad (v : Place) : Prop := Z.Ram v ∨ v.prime ∣ P.lev ∨ v.prime ∣ q

theorem finite_bad (hO : OrderApi Z) : {v | P.Bad v}.Finite :=
  hO.finite_ram.union ((finite_dvd P.lev_ne).union (finite_dvd P.prime.ne_zero))

/-- The bad places as a finset. -/
def badS (hO : OrderApi Z) : Finset Place := (P.finite_bad hO).toFinset

theorem mem_badS {hO : OrderApi Z} {v : Place} : v ∈ P.badS hO ↔ P.Bad v :=
  Set.Finite.mem_toFinset _

variable {P} in
theorem not_ram {v : Place} (h : ¬ P.Bad v) : ¬ Z.Ram v := fun h' => h (Or.inl h')

variable {P} in
theorem lev_zero {v : Place} (h : ¬ P.Bad v) : ¬ v.prime ∣ P.lev :=
  fun h' => h (Or.inr (Or.inl h'))

variable {P} in
theorem q_zero {v : Place} (h : ¬ P.Bad v) : ¬ v.prime ∣ q :=
  fun h' => h (Or.inr (Or.inr h'))

variable [NeZero q] (hL : LocalApi Z) (hA : X.Api)
include hL hA

theorem cm_incl {v : Place} (hv : ¬ Z.An v) (g : Z.Gv v) {a : X.A}
    (ha : X.comp v a = 1) : P.cov.cm (X.incl v g) a = 0 :=
  Cov.cm_eq_zero_of_nofin (hL.no_finite_index v hv) (X.incl v) (fun g => hA.commute v g a ha) g

theorem cm_eq_sum (T : Finset Place) (hT : ∀ v ∈ T, ¬ Z.An v)
    (a b : X.A) (hab : Commute a b)
    (hK : ∀ v ∉ T, X.comp v a ∈ P.Kl v ∧ X.comp v b ∈ P.Kl v) :
    P.cov.cm a b = ∑ v ∈ T, P.lc v (X.comp v a) (X.comp v b) := by
  induction T using Finset.induction_on generalizing a b with
  | empty =>
    exact P.cm_eq_zero_of_lev (fun v => (hK v (by simp)).1)
      (fun v => (hK v (by simp)).2) hab
  | insert v T hv ih =>
    have hr := hT v (Finset.mem_insert_self _ _)
    have hT' : ∀ w ∈ T, ¬ Z.An w := fun w hw => hT w (Finset.mem_insert_of_mem hw)
    have hc := commute_cut (v := v) hab
    have ih' := ih hT' _ _ hc fun w hw => by
      by_cases e : w = v
      · subst e; rw [comp_cut, comp_cut]; exact ⟨one_mem _, one_mem _⟩
      · rw [comp_cut_ne e, comp_cut_ne e]
        exact hK w (by simp [e, hw])
    rw [Finset.sum_insert hv, Finset.sum_congr rfl fun w hw => by
      have e : w ≠ v := fun e => hv (e ▸ hw)
      rw [← comp_cut_ne e a, ← comp_cut_ne e b], ← ih']
    have c1 := (hab.map (X.comp v)).map (X.incl v)
    have c2 := hA.commute v (X.comp v a) _ (comp_cut v b)
    have c3 := hA.commute v (X.comp v b) _ (comp_cut v a)
    conv_lhs => rw [← incl_mul_cut v a, ← incl_mul_cut v b]
    rw [Cov.cm_mul_left (c1.mul_right c2) (c3.symm.mul_right hc), Cov.cm_mul_right c1 c2,
      Cov.cm_mul_right c3.symm hc, P.cm_incl hL hA hr _ (comp_cut v b), Cov.cm_swap c3,
      P.cm_incl hL hA hr _ (comp_cut v a)]
    simp [lc]

/-- **The product formula.** -/
theorem sum_lc {g h : Z.G} (hgh : Commute g h) (T : Finset Place)
    (hT : ∀ v ∈ T, ¬ Z.An v)
    (hK : ∀ v ∉ T, Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v h ∈ P.Kl v) :
    ∑ v ∈ T, P.lc v (Z.toLoc v g) (Z.toLoc v h) = 0 := by
  have := P.cm_eq_sum hL hA T hT _ _ ((hgh.map X.ι).map X.θ) fun v hv => by
    rw [X.θ_ι, X.θ_ι]; exact hK v hv
  have h0 : P.cov.cm (X.θ (X.ι g)) (X.θ (X.ι h)) = 0 := Cov.cm_of_commute (C := P.cov)
    (hgh.map P.gl)
  simp only [X.θ_ι] at this
  rw [← this, h0]

omit hL hA

end PQ

variable [NeZero q] (hL : LocalApi Z) (hA : X.Api)

include hL hA in
theorem cm_cross {E : Type} [Group E] (C : Cov X.A E q) {v : Place} (hv : ¬ Z.An v) (g : Z.Gv v)
    {a : X.A} (ha : X.comp v a = 1) : C.cm (X.incl v g) a = 0 :=
  Cov.cm_eq_zero_of_nofin (hL.no_finite_index v hv) (X.incl v) (fun g => hA.commute v g a ha) g

variable (X q) in
/-- A cover of `G(𝔸_f)` with a splitting `σ` over `∏ Kl v` and a global splitting. -/
structure Gl (E : Type) [Group E] where
  cov : Cov X.A E q
  σ : Subgroup E
  inj_σ : cov.Inj σ
  Kl : ∀ v, Subgroup (Z.Gv v)
  exists_σ : ∀ a : X.A, (∀ v, X.comp v a ∈ Kl v) → ∃ e ∈ σ, cov.θ e = a
  gl : Z.G →* E
  θ_gl : ∀ g, cov.θ (gl g) = X.θ (X.ι g)

/-! ### Gluing local splittings -/

namespace Gl

variable {E : Type} [Group E] (P : Gl X q E)

/-! ### Gluing local splittings -/

/-- Local splittings outside `V`. -/
structure LSec (V : Finset Place) where
  an : ∀ v ∉ V, ¬ Z.An v
  fin : ∀ g : Z.G, {v | v ∉ V ∧ Z.toLoc v g ∉ P.Kl v}.Finite
  s : ∀ v : Place, Z.Gv v →* E
  θ_s : ∀ v ∉ V, ∀ g, P.cov.θ (s v g) = X.incl v g
  s_mem : ∀ v ∈ V, ∀ g, s v g = 1
  mem : ∀ v ∉ V, ∀ g ∈ P.Kl v, s v g ∈ P.σ

/-- The splitting over the part of `K(lev)` supported outside `T`. -/
def tail (V T : Finset Place) : Subgroup E where
  carrier := {e | e ∈ P.σ ∧ ∀ v, X.comp v (P.cov.θ e) ∈ P.Kl v ∧
    (v ∈ T → v ∉ V → X.comp v (P.cov.θ e) = 1)}
  one_mem' := ⟨one_mem _, fun v => by simp⟩
  mul_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨mul_mem h1 h3, fun v => by
    rw [map_mul, map_mul]; exact ⟨mul_mem (h2 v).1 (h4 v).1, fun hv hr => by
      rw [(h2 v).2 hv hr, (h4 v).2 hv hr, one_mul]⟩⟩
  inv_mem' := fun ⟨h1, h2⟩ => ⟨inv_mem h1, fun v => by
    rw [map_inv, map_inv]; exact ⟨inv_mem (h2 v).1, fun hv hr => by
      rw [(h2 v).2 hv hr, inv_one]⟩⟩

namespace LSec

variable {P} {V : Finset Place} (L : P.LSec V)

include hL hA

theorem comm {v : Place} (g : Z.Gv v) {f : E} (hf : v ∉ V → X.comp v (P.cov.θ f) = 1) :
    Commute (L.s v g) f := by
  by_cases hr : v ∈ V
  · rw [L.s_mem v hr]; exact Commute.one_left _
  exact Cov.commute_of_cm (hA.commute v g _ (hf hr)) (L.θ_s v hr g) rfl
    (cm_cross hL hA P.cov (L.an v hr) g (hf hr))

omit hL hA in
theorem comp_s (v w : Place) (g : Z.Gv v) :
    X.comp w (P.cov.θ (L.s v g)) = if w = v ∧ v ∉ V then X.comp w (X.incl v g) else 1 := by
  by_cases hr : v ∈ V
  · simp [hr, L.s_mem v hr]
  rw [L.θ_s v hr]
  by_cases e : w = v
  · simp [e, hr]
  · simp [e, X.comp_incl_ne v w e]

theorem comm' {v w : Place} (h : v ≠ w) (g : Z.Gv v) (g' : Z.Gv w) :
    Commute (L.s v g) (L.s w g') := L.comm hL hA g fun _ => by rw [comp_s]; simp [h]

/-- The product of the local splittings over `T`. -/
def hd (T : Finset Place) (a : X.A) : E :=
  T.noncommProd (fun v => L.s v (X.comp v a)) fun _ _ _ _ h => L.comm' hL hA h _ _

theorem hd_empty (a : X.A) : L.hd hL hA ∅ a = 1 := rfl

theorem hd_insert {T : Finset Place} {v : Place} (hv : v ∉ T) (a : X.A) :
    L.hd hL hA (insert v T) a = L.s v (X.comp v a) * L.hd hL hA T a :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hv

theorem comp_hd (T : Finset Place) (a : X.A) (w : Place) :
    X.comp w (P.cov.θ (L.hd hL hA T a)) = if w ∈ T ∧ w ∉ V then X.comp w a else 1 := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    rw [L.hd_insert hL hA hv, map_mul, map_mul, ih, comp_s]
    by_cases e : w = v
    · subst e; simp [hv, X.comp_incl]
    · simp [e]

theorem comm_hd {T : Finset Place} (a : X.A) {f : E}
    (hf : ∀ v ∈ T, v ∉ V → X.comp v (P.cov.θ f) = 1) : Commute (L.hd hL hA T a) f :=
  (Finset.noncommProd_commute _ _ _ _ fun v hv => (L.comm hL hA _ (hf v hv)).symm).symm

theorem hd_mul (T : Finset Place) (a b : X.A) :
    L.hd hL hA T (a * b) = L.hd hL hA T a * L.hd hL hA T b := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    have c : Commute (L.s v (X.comp v b)) (L.hd hL hA T a) :=
      L.comm hL hA _ fun _ => by rw [comp_hd]; simp [hv]
    rw [L.hd_insert hL hA hv, L.hd_insert hL hA hv, L.hd_insert hL hA hv, ih, map_mul, map_mul,
      mul_assoc, ← mul_assoc (L.s v (X.comp v b)), c.eq]
    simp only [mul_assoc]

theorem hd_congr {T : Finset Place} {a b : X.A}
    (h : ∀ v ∈ T, v ∉ V → X.comp v a = X.comp v b) : L.hd hL hA T a = L.hd hL hA T b :=
  Finset.noncommProd_congr rfl (fun v hv => by
    by_cases hr : v ∈ V
    · rw [L.s_mem v hr, L.s_mem v hr]
    · rw [h v hv hr]) _

theorem hd_one (T : Finset Place) : L.hd hL hA T 1 = 1 := by
  induction T using Finset.induction_on with
  | empty => rfl
  | insert v T hv ih => rw [L.hd_insert hL hA hv, ih, map_one, map_one, one_mul]

/-- The glued splitting over the elements lying in `K(lev)` outside `T`. -/
def glue (T : Finset Place) : Subgroup E where
  carrier := {e | ∃ f ∈ P.tail V T, e = L.hd hL hA T (P.cov.θ e) * f}
  one_mem' := ⟨1, one_mem _, by rw [map_one, hd_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, e1⟩ ⟨f', hf', e2⟩
    refine ⟨f * f', mul_mem hf hf', ?_⟩
    rw [map_mul, L.hd_mul]
    conv_lhs => rw [e1, e2]
    rw [mul_assoc, ← mul_assoc f, ← (L.comm_hd hL hA _ fun v hv => (hf.2 v).2 hv).eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro e ⟨f, hf, e1⟩
    have : L.hd hL hA T (P.cov.θ e⁻¹) = (L.hd hL hA T (P.cov.θ e))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← L.hd_mul, ← map_mul, inv_mul_cancel, map_one, hd_one])
    refine ⟨f⁻¹, inv_mem hf, ?_⟩
    rw [this]
    conv_lhs => rw [e1]
    rw [_root_.mul_inv_rev, (L.comm_hd hL hA _ fun v hv => (hf.2 v).2 hv).inv_inv.eq]

theorem mem_glue {T : Finset Place} (a : X.A) {f : E} (hf : f ∈ P.tail V T) :
    L.hd hL hA T a * f ∈ L.glue hL hA T := ⟨f, hf, by
  congr 1
  refine L.hd_congr hL hA fun v hv hr => ?_
  rw [map_mul, map_mul, comp_hd, (hf.2 v).2 hv hr, mul_one]; simp [hv, hr]⟩

theorem inj_glue (T : Finset Place) : P.cov.Inj (L.glue hL hA T) := by
  rintro t ⟨f, hf, e⟩
  rw [Cov.θ_ι, hd_one, one_mul] at e
  exact P.inj_σ t (e ▸ hf.1)

theorem exists_glue {T : Finset Place} {a : X.A}
    (ha : ∀ v, ¬ (v ∈ T ∧ v ∉ V) → X.comp v a ∈ P.Kl v) :
    ∃ e ∈ L.glue hL hA T, P.cov.θ e = a := by
  have hb : ∀ w, X.comp w ((P.cov.θ (L.hd hL hA T a))⁻¹ * a) =
      if w ∈ T ∧ w ∉ V then 1 else X.comp w a := fun w => by
    rw [map_mul, map_inv, comp_hd]; split_ifs <;> simp
  obtain ⟨f, hf, hf'⟩ := P.exists_σ _ fun w => by
    rw [hb]; split_ifs with h
    exacts [one_mem _, ha w h]
  refine ⟨_, L.mem_glue hL hA a (f := f) ⟨hf, fun w => ?_⟩, by rw [map_mul, hf', mul_inv_cancel_left]⟩
  rw [hf', hb]
  split_ifs with h
  exacts [⟨one_mem _, fun _ _ => rfl⟩, ⟨ha w h, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩]

theorem comp_tail {T : Finset Place} {e f : E} (e1 : e = L.hd hL hA T (P.cov.θ e) * f)
    {w : Place} (hw : w ∉ T) : X.comp w (P.cov.θ e) = X.comp w (P.cov.θ f) := by
  conv_lhs => rw [e1]
  rw [map_mul, map_mul, comp_hd]; simp [hw]

theorem glue_insert {T : Finset Place} {v : Place} :
    L.glue hL hA T ≤ L.glue hL hA (insert v T) := by
  by_cases hT : v ∈ T
  · rw [Finset.insert_eq_of_mem hT]
  rintro e ⟨f, hf, e1⟩
  set c := L.s v (X.comp v (P.cov.θ e)) with hc
  have hcv := L.comp_tail hL hA e1 hT
  have hcm : c ∈ P.σ := by
    by_cases hr : v ∈ V
    · rw [hc, L.s_mem v hr]; exact one_mem _
    rw [hc, hcv]
    exact L.mem v hr _ (hf.2 v).1
  have hf' : c⁻¹ * f ∈ P.tail V (insert v T) := by
    refine ⟨mul_mem (inv_mem hcm) hf.1, fun w => ?_⟩
    rw [map_mul, map_mul, map_inv, map_inv, hc, comp_s]
    by_cases h : w = v ∧ v ∉ V
    · obtain ⟨rfl, hr⟩ := h
      rw [ite_eq_left ⟨rfl, hr⟩, X.comp_incl, hcv, inv_mul_cancel]
      exact ⟨one_mem _, fun _ _ => rfl⟩
    · rw [ite_eq_right h, inv_one, one_mul]
      refine ⟨(hf.2 w).1, fun hw hr => (hf.2 w).2 ?_ hr⟩
      exact (Finset.mem_insert.1 hw).resolve_left fun e => h ⟨e, e ▸ hr⟩
  have := L.mem_glue hL hA (P.cov.θ e) hf'
  have c2 : Commute c (L.hd hL hA T (P.cov.θ e)) := L.comm hL hA _ fun _ => by rw [comp_hd]; simp [hT]
  rwa [L.hd_insert hL hA hT, ← hc, c2.eq, mul_assoc, mul_inv_cancel_left, ← e1] at this

theorem glue_union (T U : Finset Place) :
    L.glue hL hA T ≤ L.glue hL hA (U ∪ T) := by
  induction U using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | insert v U _ ih =>
    rw [Finset.insert_union]
    exact ih.trans (L.glue_insert hL hA)

/-- The glued splitting over all elements lying in `K(lev)` on `V`. -/
def all : Subgroup E where
  carrier := {e | ∃ T, e ∈ L.glue hL hA T}
  one_mem' := ⟨∅, one_mem _⟩
  mul_mem' := fun ⟨T, he⟩ ⟨U, hf⟩ =>
    ⟨U ∪ T, mul_mem (L.glue_union hL hA T U he)
      (Finset.union_comm T U ▸ L.glue_union hL hA U T hf)⟩
  inv_mem' := fun ⟨T, he⟩ => ⟨T, inv_mem he⟩

theorem inj_all : P.cov.Inj (L.all hL hA) := fun t ⟨T, h⟩ => L.inj_glue hL hA T t h

theorem exists_all {g : Z.G} (hg : ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v) :
    ∃ e ∈ L.all hL hA, P.cov.θ e = X.θ (X.ι g) := by
  obtain ⟨e, he, he'⟩ := L.exists_glue hL hA (T := (L.fin g).toFinset)
    (a := X.θ (X.ι g)) fun v hv => by
      rw [X.θ_ι]
      by_cases h : v ∈ V
      · exact hg v h
      · by_contra h'
        exact hv ⟨(Set.Finite.mem_toFinset _).2 ⟨h, h'⟩, h⟩
  exact ⟨e, ⟨_, he⟩, he'⟩

theorem mem_σ_of_all {e : E} (he : e ∈ L.all hL hA)
    (h : ∀ v, X.comp v (P.cov.θ e) ∈ P.Kl v) : e ∈ P.σ := by
  obtain ⟨T, f, hf, e1⟩ := he
  rw [e1]
  refine mul_mem (Subgroup.noncommProd_mem _ _ fun v _ => ?_) hf.1
  by_cases hv : v ∈ V
  · rw [L.s_mem v hv]; exact one_mem _
  · exact L.mem v hv _ (h v)

/-- The difference between the global and the glued splitting. -/
def df (g : Z.G) : ZMod q :=
  if h : ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v then P.cov.df (P.gl g) (L.exists_all hL hA h).choose
  else 0

theorem df_spec {g : Z.G} {e : E} (hg : ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v)
    (he : e ∈ L.all hL hA) (he' : P.cov.θ e = X.θ (X.ι g)) :
    P.gl g = P.cov.ι (L.df hL hA g) * e := by
  obtain ⟨h1, h2⟩ := (L.exists_all hL hA hg).choose_spec
  rw [df, dif_pos hg, ← (L.inj_all hL hA).eq h1 he (h2.trans he'.symm)]
  exact Cov.df_spec ((P.θ_gl g).trans h2.symm)

theorem df_eq {g : Z.G} {e : E} {c : ZMod q} (hg : ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v)
    (he : e ∈ L.all hL hA) (he' : P.cov.θ e = X.θ (X.ι g)) (h : P.gl g = P.cov.ι c * e) :
    L.df hL hA g = c := P.cov.ι_mul_inj ((L.df_spec hL hA hg he he').symm.trans h)

/-- The difference between the global and the glued splitting vanishes near `1` on `V`. -/
theorem exists_df_zero (hq : q.Prime) (hS : SemiAbOn Z) (d : ℕ)
    (hK : ∀ g, Z.NearOn V d g → ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v) :
    ∃ m, d ≤ m ∧ ∀ g, Z.NearOn V m g → L.df hL hA g = 0 := by
  obtain ⟨m, hm⟩ := hS V (fun v hv => by_contra fun h => L.an v h hv) d q hq (L.df hL hA) fun g h hg hh => by
    obtain ⟨e, he, e1⟩ := L.exists_all hL hA (hK g hg)
    obtain ⟨f, hf, e2⟩ := L.exists_all hL hA (hK h hh)
    have hgh : ∀ v ∈ V, Z.toLoc v (g * h) ∈ P.Kl v := fun v hv => by
      rw [map_mul]; exact mul_mem (hK g hg v hv) (hK h hh v hv)
    have e3 : P.cov.θ (e * f) = X.θ (X.ι (g * h)) := by simp [e1, e2]
    refine P.cov.ι_mul_inj ((L.df_spec hL hA hgh (mul_mem he hf) e3).symm.trans ?_)
    rw [map_mul, L.df_spec hL hA (hK g hg) he e1, L.df_spec hL hA (hK h hh) hf e2, mul_assoc,
      P.cov.mul_ι, P.cov.ι_ι]
  exact ⟨max m d, le_max_right _ _, fun g hg => hm g fun v hv =>
    Ksub_anti (le_max_left _ _) (hg v hv)⟩

/-- The glued lift of an element lying in `Kl w` for all `w ≠ v`. -/
theorem exists_single {g : Z.G} {v : Place} (hv : v ∉ V)
    (hg : ∀ w, w ≠ v → Z.toLoc w g ∈ P.Kl w) :
    ∃ f ∈ P.σ, L.s v (Z.toLoc v g) * f ∈ L.all hL hA ∧
      P.cov.θ (L.s v (Z.toLoc v g) * f) = X.θ (X.ι g) := by
  obtain ⟨e, he, e2⟩ := L.exists_glue hL hA (T := insert v ∅) (a := X.θ (X.ι g)) fun w hw => by
    rw [X.θ_ι]; exact hg w fun h => hw ⟨h ▸ Finset.mem_insert_self _ _, h ▸ hv⟩
  obtain ⟨f, hf, e1⟩ := id he
  rw [e2, L.hd_insert hL hA (Finset.notMem_empty _), hd_empty, mul_one, X.θ_ι] at e1
  subst e1
  exact ⟨f, hf.1, ⟨_, he⟩, e2⟩

end LSec

end Gl

namespace PQ

variable (P : PQ X q)

/-- The gluing data of `P`. -/
def gluing : Gl X q P.Ext := ⟨P.cov, P.σ, P.inj_σ, P.Kl, fun _ h => P.exists_σ h, P.gl, P.θ_gl⟩

include hL hA in
/-- If the symbol vanishes at every good place, the extension is absurd. -/
theorem false_of_symZ (hO : OrderApi Z) (hS : SemiAbOn Z)
    (h0 : ∀ v (hv : ¬ P.Bad v), SymZ (P.sy (mdl (not_ram hv)))) : False := by
  have key : ∀ v, ∃ s : Z.Gv v →* P.Ext, (P.Bad v → ∀ g, s g = 1) ∧ (¬ P.Bad v →
      (∀ g, P.cov.θ (s g) = X.incl v g) ∧ ∀ g ∈ P.Kl v, s g ∈ P.σ) := fun v => by
    by_cases hv : P.Bad v
    · exact ⟨1, fun _ _ => rfl, fun h => absurd hv h⟩
    obtain ⟨s, hs, hs'⟩ := P.exists_lsec _ (lev_zero hv) (q_zero hv) (h0 v hv)
    exact ⟨s, fun h => absurd h hv, fun _ => ⟨hs, fun g hg => hs' g (P.Kl_eq (lev_zero hv) ▸ hg)⟩⟩
  choose s hs using key
  let L : P.gluing.LSec (P.badS hO) :=
    ⟨fun v hv => not_an (not_ram (mt P.mem_badS.2 hv)),
      fun g => (finite_not_inK g X).subset fun v hv => by
        have h := P.Kl_eq (lev_zero (mt P.mem_badS.2 hv.1))
        intro h'
        exact hv.2 (show _ ∈ P.Kl v by rw [h]; exact h'), s,
      fun v hv => ((hs v).2 (mt P.mem_badS.2 hv)).1, fun v hv => (hs v).1 (P.mem_badS.1 hv),
      fun v hv => ((hs v).2 (mt P.mem_badS.2 hv)).2⟩
  set V := P.badS hO
  set d := V.sup fun v => ordN v P.lev
  have hK : ∀ g, Z.NearOn V d g → ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v := fun g hg v hv =>
    Ksub_anti (Finset.le_sup (f := fun v => ordN v P.lev) hv) (hg v hv)
  obtain ⟨m, hdm, hm⟩ := L.exists_df_zero hL hA P.prime hS d hK
  obtain ⟨l, hl, hl'⟩ := exists_level V m
  refine P.false_of_mem_σ hA hl fun g hg => ?_
  have hg' : ∀ v, Z.toLoc v g ∈ Ksub Z v (ordN v l) := fun v => by rw [← X.θ_ι]; exact hg v
  have hnear : Z.NearOn V m g := fun v hv => Ksub_anti (hl' v hv) (hg' v)
  have hk := hK g fun v hv => Ksub_anti hdm (hnear v hv)
  obtain ⟨e, he, e1⟩ := L.exists_all hL hA hk
  have := L.df_spec hL hA hk he e1
  rw [hm g hnear, Cov.ι_zero, one_mul] at this
  rw [show P.gl g = e from this]
  refine L.mem_σ_of_all hL hA he fun v => ?_
  rw [e1, X.θ_ι]
  by_cases hv : v ∈ V
  · exact hk v hv
  · change _ ∈ P.Kl v
    rw [P.Kl_eq (lev_zero (mt P.mem_badS.2 hv))]
    exact Ksub_anti (Nat.zero_le _) (hg' v)

end PQ

end CountCover.Mt

end
end
