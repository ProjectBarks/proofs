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

public import OddDegreeKernel.Metaplectic.LCov
public import OddDegreeKernel.Multinorm.Depth
import all OddDegreeKernel.Metaplectic.LCov
import all OddDegreeKernel.Multinorm.Depth

/-!
# Decomposition of the central extension over the places

The commutator pairing on `G(𝔸_f)` is the sum of the local pairings. If every local
extension splits, the local splittings glue to a splitting over the elements deep at the
ramified places, and comparing it with the global splitting gives a contradiction.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open WithZero OddDegreeKernel Inputs LayerPart.Ord
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

theorem finite_not_Ksub (x : Z.G) : {v : Place | Z.toLoc v x ∉ Ksub Z v 0}.Finite :=
  (finite_not_dp (val x)).subset fun v hv h => hv (mem_Ksub0.2 h)

/-! ### Removing a component -/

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

namespace PQ

variable (P : PQ X q)

theorem cm_incl [NeZero q] (hA : X.Api) (hI : Isotropic Z) {v : Place} (hv : ¬ Z.Ram v) (g : Z.Gv v) {a : X.A}
    (ha : X.comp v a = 1) : P.cov.cm (X.incl v g) a = 0 :=
  Cov.cm_eq_zero_of_nofin (nofin_Gv hI hv) (X.incl v) (fun g => hA.commute v g a ha) g

theorem cm_eq_sum [NeZero q] (hA : X.Api) (hI : Isotropic Z) (T : Finset Place) (hT : ∀ v ∈ T, ¬ Z.Ram v)
    (a b : X.A) (hab : Commute a b)
    (hK : ∀ v ∉ T, X.comp v a ∈ P.Kl v ∧ X.comp v b ∈ P.Kl v) :
    P.cov.cm a b = ∑ v ∈ T, P.lc v (X.comp v a) (X.comp v b) := by
  induction T using Finset.induction_on generalizing a b with
  | empty =>
    exact P.cm_eq_zero_of_lev (P.mem_Kn_iff.2 fun v => (hK v (by simp)).1)
      (P.mem_Kn_iff.2 fun v => (hK v (by simp)).2) hab
  | insert v T hv ih =>
    have hr := hT v (Finset.mem_insert_self _ _)
    have hT' : ∀ w ∈ T, ¬ Z.Ram w := fun w hw => hT w (Finset.mem_insert_of_mem hw)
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
      Cov.cm_mul_right c3.symm hc, P.cm_incl hA hI hr _ (comp_cut v b), Cov.cm_swap c3,
      P.cm_incl hA hI hr _ (comp_cut v a)]
    simp [lc]

/-- **The product formula.** -/
theorem sum_lc [NeZero q] (hA : X.Api) (hI : Isotropic Z) {g h : Z.G} (hgh : Commute g h) (T : Finset Place)
    (hT : ∀ v ∈ T, ¬ Z.Ram v)
    (hK : ∀ v ∉ T, Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v h ∈ P.Kl v) :
    ∑ v ∈ T, P.lc v (Z.toLoc v g) (Z.toLoc v h) = 0 := by
  have := P.cm_eq_sum hA hI T hT _ _ ((hgh.map X.ι).map X.θ) fun v hv => by
    rw [X.θ_ι, X.θ_ι]; exact hK v hv
  have h0 : P.cov.cm (X.θ (X.ι g)) (X.θ (X.ι h)) = 0 := Cov.cm_of_commute (C := P.cov)
    (hgh.map P.gl)
  simp only [X.θ_ι] at this
  rw [← this, h0]

/-- A finite set of split places outside which `g` and `h` lie in `K(lev)`. -/
theorem exists_supp {g h : Z.G}
    (hr : ∀ v, Z.Ram v → Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v h ∈ P.Kl v) (T₀ : Finset Place) :
    ∃ T : Finset Place, (∀ v ∈ T, ¬ Z.Ram v) ∧ (∀ v ∈ T₀, ¬ Z.Ram v → v ∈ T) ∧
      ∀ v ∉ T, Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v h ∈ P.Kl v := by
  let U := T₀ ∪ (finite_not_Ksub g).toFinset ∪ (finite_not_Ksub h).toFinset ∪
    (finite_dvd P.lev_ne).toFinset
  refine ⟨U.filter fun v => ¬ Z.Ram v, fun v hv => (Finset.mem_filter.1 hv).2,
    fun v hv hr => Finset.mem_filter.2 ⟨by simp [U, hv], hr⟩, fun v hv => ?_⟩
  by_cases r : Z.Ram v
  · exact hr v r
  have : v ∉ U := fun h => hv (Finset.mem_filter.2 ⟨h, r⟩)
  simp only [U, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
    not_not] at this
  rw [P.Kl_eq this.2]
  exact ⟨this.1.1.2, this.1.2⟩

end PQ

/-! ### Gluing local splittings -/

namespace PQ

variable (P : PQ X q)

/-- Local splittings at the split places, trivial at the ramified ones. -/
structure LSec where
  s : ∀ v : Place, Z.Gv v →* P.Ext
  θ_s : ∀ v, ¬ Z.Ram v → ∀ g, P.cov.θ (s v g) = X.incl v g
  s_ram : ∀ v, Z.Ram v → ∀ g, s v g = 1
  mem : ∀ v, ¬ Z.Ram v → ¬ v.prime ∣ P.lev → ∀ g ∈ Ksub Z v 0, s v g ∈ P.σ
  near : ∀ v, ¬ Z.Ram v → ∃ n, ∀ g ∈ Ksub Z v n, s v g ∈ P.σ

theorem nonempty_lsec [NeZero q] (h0 : ∀ v (hv : ¬ Z.Ram v), SymZ (P.sy hv)) :
    Nonempty P.LSec := by
  have key : ∀ v, ∃ s : Z.Gv v →* P.Ext, (Z.Ram v → ∀ g, s g = 1) ∧ (¬ Z.Ram v →
      (∀ g, P.cov.θ (s g) = X.incl v g) ∧
      (¬ v.prime ∣ P.lev → ∀ g ∈ Ksub Z v 0, s g ∈ P.σ) ∧
      ∃ n, ∀ g ∈ Ksub Z v n, s g ∈ P.σ) := fun v => by
    by_cases hv : Z.Ram v
    · exact ⟨1, fun _ _ => rfl, fun h => absurd hv h⟩
    obtain ⟨s, hs⟩ := P.exists_lsec hv (h0 v hv)
    exact ⟨s, fun h => absurd h hv, fun _ => hs⟩
  choose s hs using key
  exact ⟨⟨s, fun v hv => ((hs v).2 hv).1, fun v => (hs v).1, fun v hv => ((hs v).2 hv).2.1,
    fun v hv => ((hs v).2 hv).2.2⟩⟩

/-- The split places dividing the level. -/
def T₀ : Finset Place := (finite_dvd P.lev_ne).toFinset.filter fun v => ¬ Z.Ram v

theorem mem_T₀ {v : Place} : v ∈ P.T₀ ↔ v.prime ∣ P.lev ∧ ¬ Z.Ram v := by
  simp [T₀]

/-- The splitting over the part of `K(lev)` supported outside `T`. -/
def tail (T : Finset Place) : Subgroup P.Ext where
  carrier := {e | e ∈ P.σ ∧ ∀ v, X.comp v (P.cov.θ e) ∈ P.Kl v ∧
    (v ∈ T → ¬ Z.Ram v → X.comp v (P.cov.θ e) = 1)}
  one_mem' := ⟨one_mem _, fun v => by simp⟩
  mul_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨mul_mem h1 h3, fun v => by
    rw [map_mul, map_mul]; exact ⟨mul_mem (h2 v).1 (h4 v).1, fun hv hr => by
      rw [(h2 v).2 hv hr, (h4 v).2 hv hr, one_mul]⟩⟩
  inv_mem' := fun ⟨h1, h2⟩ => ⟨inv_mem h1, fun v => by
    rw [map_inv, map_inv]; exact ⟨inv_mem (h2 v).1, fun hv hr => by
      rw [(h2 v).2 hv hr, inv_one]⟩⟩

variable {P} [NeZero q]

namespace LSec

variable (L : P.LSec) (hA : X.Api) (hI : Isotropic Z)
include hA hI

theorem comm {v : Place} (g : Z.Gv v) {f : P.Ext} (hf : ¬ Z.Ram v → X.comp v (P.cov.θ f) = 1) :
    Commute (L.s v g) f := by
  by_cases hr : Z.Ram v
  · rw [L.s_ram v hr]; exact Commute.one_left _
  exact Cov.commute_of_cm (hA.commute v g _ (hf hr)) (L.θ_s v hr g) rfl
    (P.cm_incl hA hI hr g (hf hr))

omit hA hI in
theorem comp_s (v w : Place) (g : Z.Gv v) :
    X.comp w (P.cov.θ (L.s v g)) = if w = v ∧ ¬ Z.Ram v then X.comp w (X.incl v g) else 1 := by
  by_cases hr : Z.Ram v
  · simp [hr, L.s_ram v hr]
  rw [L.θ_s v hr]
  by_cases e : w = v
  · simp [e, hr]
  · simp [e, X.comp_incl_ne v w e]

theorem comm' {v w : Place} (h : v ≠ w) (g : Z.Gv v) (g' : Z.Gv w) :
    Commute (L.s v g) (L.s w g') := L.comm hA hI g fun _ => by rw [comp_s]; simp [h]

/-- The product of the local splittings over `T`. -/
def hd (T : Finset Place) (a : X.A) : P.Ext :=
  T.noncommProd (fun v => L.s v (X.comp v a)) fun _ _ _ _ h => L.comm' hA hI h _ _

theorem hd_empty (a : X.A) : L.hd hA hI ∅ a = 1 := rfl

theorem hd_insert {T : Finset Place} {v : Place} (hv : v ∉ T) (a : X.A) :
    L.hd hA hI (insert v T) a = L.s v (X.comp v a) * L.hd hA hI T a :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hv

theorem comp_hd (T : Finset Place) (a : X.A) (w : Place) :
    X.comp w (P.cov.θ (L.hd hA hI T a)) = if w ∈ T ∧ ¬ Z.Ram w then X.comp w a else 1 := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    rw [L.hd_insert hA hI hv, map_mul, map_mul, ih, comp_s]
    by_cases e : w = v
    · subst e; simp [hv, X.comp_incl]
    · simp [e]

theorem comm_hd {T : Finset Place} (a : X.A) {f : P.Ext}
    (hf : ∀ v ∈ T, ¬ Z.Ram v → X.comp v (P.cov.θ f) = 1) : Commute (L.hd hA hI T a) f :=
  (Finset.noncommProd_commute _ _ _ _ fun v hv => (L.comm hA hI _ (hf v hv)).symm).symm

theorem hd_mul (T : Finset Place) (a b : X.A) :
    L.hd hA hI T (a * b) = L.hd hA hI T a * L.hd hA hI T b := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    have c : Commute (L.s v (X.comp v b)) (L.hd hA hI T a) :=
      L.comm hA hI _ fun _ => by rw [comp_hd]; simp [hv]
    rw [L.hd_insert hA hI hv, L.hd_insert hA hI hv, L.hd_insert hA hI hv, ih, map_mul, map_mul,
      mul_assoc, ← mul_assoc (L.s v (X.comp v b)), c.eq]
    simp only [mul_assoc]

theorem hd_congr {T : Finset Place} {a b : X.A}
    (h : ∀ v ∈ T, ¬ Z.Ram v → X.comp v a = X.comp v b) : L.hd hA hI T a = L.hd hA hI T b :=
  Finset.noncommProd_congr rfl (fun v hv => by
    by_cases hr : Z.Ram v
    · rw [L.s_ram v hr, L.s_ram v hr]
    · rw [h v hv hr]) _

theorem hd_one (T : Finset Place) : L.hd hA hI T 1 = 1 := by
  induction T using Finset.induction_on with
  | empty => rfl
  | insert v T hv ih => rw [L.hd_insert hA hI hv, ih, map_one, map_one, one_mul]

/-- The glued splitting over the elements lying in `K(lev)` outside `T`. -/
def glue (T : Finset Place) : Subgroup P.Ext where
  carrier := {e | ∃ f ∈ P.tail T, e = L.hd hA hI T (P.cov.θ e) * f}
  one_mem' := ⟨1, one_mem _, by rw [map_one, hd_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, e1⟩ ⟨f', hf', e2⟩
    refine ⟨f * f', mul_mem hf hf', ?_⟩
    rw [map_mul, L.hd_mul]
    conv_lhs => rw [e1, e2]
    rw [mul_assoc, ← mul_assoc f, ← (L.comm_hd hA hI _ fun v hv => (hf.2 v).2 hv).eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro e ⟨f, hf, e1⟩
    have : L.hd hA hI T (P.cov.θ e⁻¹) = (L.hd hA hI T (P.cov.θ e))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← L.hd_mul, ← map_mul, inv_mul_cancel, map_one, hd_one])
    refine ⟨f⁻¹, inv_mem hf, ?_⟩
    rw [this]
    conv_lhs => rw [e1]
    rw [_root_.mul_inv_rev, (L.comm_hd hA hI _ fun v hv => (hf.2 v).2 hv).inv_inv.eq]

theorem mem_glue {T : Finset Place} (a : X.A) {f : P.Ext} (hf : f ∈ P.tail T) :
    L.hd hA hI T a * f ∈ L.glue hA hI T := ⟨f, hf, by
  congr 1
  refine L.hd_congr hA hI fun v hv hr => ?_
  rw [map_mul, map_mul, comp_hd, (hf.2 v).2 hv hr, mul_one]; simp [hv, hr]⟩

theorem inj_glue (T : Finset Place) : P.cov.Inj (L.glue hA hI T) := by
  rintro t ⟨f, hf, e⟩
  rw [Cov.θ_ι, hd_one, one_mul] at e
  exact P.inj_σ t (e ▸ hf.1)

theorem exists_glue {T : Finset Place} {a : X.A}
    (ha : ∀ v, ¬ (v ∈ T ∧ ¬ Z.Ram v) → X.comp v a ∈ P.Kl v) :
    ∃ e ∈ L.glue hA hI T, P.cov.θ e = a := by
  have hb : ∀ w, X.comp w ((P.cov.θ (L.hd hA hI T a))⁻¹ * a) =
      if w ∈ T ∧ ¬ Z.Ram w then 1 else X.comp w a := fun w => by
    rw [map_mul, map_inv, comp_hd]; split_ifs <;> simp
  obtain ⟨f, hf, hf'⟩ := P.exists_σ (P.mem_Kn_iff.2 fun w => by
    rw [hb]; split_ifs with h
    exacts [one_mem _, ha w h])
  refine ⟨_, L.mem_glue hA hI a (f := f) ⟨hf, fun w => ?_⟩, by rw [map_mul, hf', mul_inv_cancel_left]⟩
  rw [hf', hb]
  split_ifs with h
  exacts [⟨one_mem _, fun _ _ => rfl⟩, ⟨ha w h, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩]

theorem comp_tail {T : Finset Place} {e f : P.Ext} (e1 : e = L.hd hA hI T (P.cov.θ e) * f)
    {w : Place} (hw : w ∉ T) : X.comp w (P.cov.θ e) = X.comp w (P.cov.θ f) := by
  conv_lhs => rw [e1]
  rw [map_mul, map_mul, comp_hd]; simp [hw]

theorem glue_insert {T : Finset Place} {v : Place} (hv : v ∉ P.T₀) :
    L.glue hA hI T ≤ L.glue hA hI (insert v T) := by
  by_cases hT : v ∈ T
  · rw [Finset.insert_eq_of_mem hT]
  rintro e ⟨f, hf, e1⟩
  set c := L.s v (X.comp v (P.cov.θ e)) with hc
  have hcv := L.comp_tail hA hI e1 hT
  have hcm : c ∈ P.σ := by
    by_cases hr : Z.Ram v
    · rw [hc, L.s_ram v hr]; exact one_mem _
    have hd : ¬ v.prime ∣ P.lev := fun hd => hv (P.mem_T₀.2 ⟨hd, hr⟩)
    rw [hc, hcv]
    exact L.mem v hr hd _ (P.Kl_eq hd ▸ (hf.2 v).1)
  have hf' : c⁻¹ * f ∈ P.tail (insert v T) := by
    refine ⟨mul_mem (inv_mem hcm) hf.1, fun w => ?_⟩
    rw [map_mul, map_mul, map_inv, map_inv, hc, comp_s]
    by_cases h : w = v ∧ ¬ Z.Ram v
    · obtain ⟨rfl, hr⟩ := h
      rw [ite_eq_left ⟨rfl, hr⟩, X.comp_incl, hcv, inv_mul_cancel]
      exact ⟨one_mem _, fun _ _ => rfl⟩
    · rw [ite_eq_right h, inv_one, one_mul]
      refine ⟨(hf.2 w).1, fun hw hr => (hf.2 w).2 ?_ hr⟩
      exact (Finset.mem_insert.1 hw).resolve_left fun e => h ⟨e, e ▸ hr⟩
  have := L.mem_glue hA hI (P.cov.θ e) hf'
  have c2 : Commute c (L.hd hA hI T (P.cov.θ e)) := L.comm hA hI _ fun _ => by rw [comp_hd]; simp [hT]
  rwa [L.hd_insert hA hI hT, ← hc, c2.eq, mul_assoc, mul_inv_cancel_left, ← e1] at this

theorem glue_union {T : Finset Place} (hT : P.T₀ ⊆ T) (U : Finset Place) :
    L.glue hA hI T ≤ L.glue hA hI (U ∪ T) := by
  induction U using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | insert v U _ ih =>
    rw [Finset.insert_union]
    by_cases hv : v ∈ P.T₀
    · rwa [Finset.insert_eq_of_mem (Finset.mem_union_right _ (hT hv))]
    exact ih.trans (L.glue_insert hA hI hv)

/-- The glued splitting over all elements lying in `K(lev)` at the ramified places. -/
def all : Subgroup P.Ext where
  carrier := {e | ∃ T, P.T₀ ⊆ T ∧ e ∈ L.glue hA hI T}
  one_mem' := ⟨_, subset_rfl, one_mem _⟩
  mul_mem' := fun ⟨T, hT, he⟩ ⟨U, hU, hf⟩ =>
    ⟨U ∪ T, hT.trans Finset.subset_union_right, mul_mem (L.glue_union hA hI hT U he)
      (Finset.union_comm T U ▸ L.glue_union hA hI hU T hf)⟩
  inv_mem' := fun ⟨T, hT, he⟩ => ⟨T, hT, inv_mem he⟩

theorem inj_all : P.cov.Inj (L.all hA hI) := fun t ⟨T, _, h⟩ => L.inj_glue hA hI T t h

theorem exists_all {g : Z.G} (hg : Z.NearRam P.lev g) :
    ∃ e ∈ L.all hA hI, P.cov.θ e = X.θ (X.ι g) := by
  have hr : ∀ v, Z.Ram v → Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v g ∈ P.Kl v := fun v hv =>
    ⟨hg v hv, hg v hv⟩
  obtain ⟨T, hT, hT₀, hK⟩ := P.exists_supp hr P.T₀
  obtain ⟨e, he, he'⟩ := L.exists_glue hA hI (T := T) (a := X.θ (X.ι g)) fun v hv => by
    rw [X.θ_ι]; exact (hK v fun h => hv ⟨h, hT v h⟩).1
  exact ⟨e, ⟨T, fun v hv => hT₀ v hv (P.mem_T₀.1 hv).2, he⟩, he'⟩

omit [NeZero q] hA hI in
theorem mem_of_pow {M k : ℕ} (hM : M ≠ 0) {g : Z.G} (hg : X.θ (X.ι g) ∈ X.Kn (M ^ k))
    {v : Place} (hv : v.prime ∣ M) : Z.toLoc v g ∈ Ksub Z v k := by
  have h1 : Z.toLoc v g ∈ Ksub Z v ((M ^ k).factorization v.prime) := by
    rw [← X.θ_ι g v]; exact hg v
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
  exact Ksub_anti (Nat.le_mul_of_pos_right _ ((prime_prime v).factorization_pos_of_dvd hM hv)) h1

theorem mem_σ_of_all {e : P.Ext} (he : e ∈ L.all hA hI)
    (h : ∀ v, L.s v (X.comp v (P.cov.θ e)) ∈ P.σ) : e ∈ P.σ := by
  obtain ⟨T, -, f, hf, e1⟩ := he
  rw [e1]
  exact mul_mem (Subgroup.noncommProd_mem _ _ fun v _ => h v) hf.1

omit hA hI in
theorem s_mem_σ {M k n : ℕ} (hM : M ≠ 0) (hk : n ≤ k) (hM1 : ∀ v ∈ P.T₀, v.prime ∣ M)
    (hn : ∀ v ∈ P.T₀, ∀ g ∈ Ksub Z v n, L.s v g ∈ P.σ)
    {g : Z.G} (hg : X.θ (X.ι g) ∈ X.Kn (M ^ k)) (v : Place) :
    L.s v (X.comp v (P.cov.θ (P.gl g))) ∈ P.σ := by
  change L.s v (X.comp v (X.θ (X.ι g))) ∈ _
  rw [X.θ_ι]
  by_cases hr : Z.Ram v
  · rw [L.s_ram v hr]; exact one_mem _
  by_cases hv : v ∈ P.T₀
  · exact hn v hv _ (Ksub_anti hk (mem_of_pow hM hg (hM1 v hv)))
  · have h1 : Z.toLoc v g ∈ Ksub Z v ((M ^ k).factorization v.prime) := by
      rw [← X.θ_ι g v]; exact hg v
    exact L.mem v hr (fun hd => hv (P.mem_T₀.2 ⟨hd, hr⟩)) _ (Ksub_anti (Nat.zero_le _) h1)

theorem exists_all_open (hB : AbelianMP Z) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ g : Z.G, Z.NearRam P.lev g → Z.NearRam m g → P.gl g ∈ L.all hA hI := by
  let F : Subgroup Z.G :=
    { carrier := {g | Z.NearRam P.lev g}
      one_mem' := fun v _ => by rw [map_one]; exact one_mem (Ksub Z v _)
      mul_mem' := fun ha hb v hv => by
        rw [map_mul]; exact (Ksub Z v _).mul_mem (ha v hv) (hb v hv)
      inv_mem' := fun ha v hv => by rw [map_inv]; exact (Ksub Z v _).inv_mem (ha v hv) }
  obtain ⟨s, hs⟩ := (L.inj_all hA hI).exists_section ((X.θ.comp X.ι).comp F.subtype)
    fun g => L.exists_all hA hI g.2
  have hd : ∀ g : F, P.gl g = P.cov.ι (P.cov.df (P.gl g) (s g)) * s g := fun g =>
    Cov.df_spec (hs g).2.symm
  let χ : F →* Multiplicative (ZMod q) := zhom (fun g : F => P.cov.df (P.gl g) (s g)) fun a b => by
    refine Cov.df_eq ?_
    rw [Subgroup.coe_mul, map_mul, map_mul, P.cov.ι_add]
    conv_lhs => rw [hd a, hd b]
    rw [mul_assoc, P.cov.mul_ι, mul_assoc]
  obtain ⟨m, hm, H⟩ := hB P.lev P.lev_ne F (fun _ => Iff.rfl) _ χ
  refine ⟨m, hm, fun g hg hg' => ?_⟩
  have h0 : P.cov.df (P.gl g) (s ⟨g, hg⟩) = 0 := H ⟨g, hg⟩ hg'
  have := hd ⟨g, hg⟩
  rw [h0, Cov.ι_zero, one_mul] at this
  rw [this]; exact (hs ⟨g, hg⟩).1

omit [NeZero q] hA hI in
theorem nearRam_of_dvd {M m k : ℕ} (hM : M ≠ 0) (hm : m ≠ 0) (hd : m ∣ M) (hk : m ≤ k)
    {g : Z.G} (hg : X.θ (X.ι g) ∈ X.Kn (M ^ k)) : Z.NearRam m g := fun v _ => by
  by_cases hv : v.prime ∣ m
  · exact Ksub_anti ((Nat.factorization_lt _ hm).le.trans hk) (mem_of_pow hM hg (hv.trans hd))
  · have h1 : Z.toLoc v g ∈ Ksub Z v ((M ^ k).factorization v.prime) := by
      rw [← X.θ_ι g v]; exact hg v
    change Z.toLoc v g ∈ Ksub Z v (m.factorization v.prime)
    rw [Nat.factorization_eq_zero_of_not_dvd hv]
    exact Ksub_anti (Nat.zero_le _) h1

/-- If every local extension splits, the extension is absurd. -/
theorem false (hB : AbelianMP Z) (L : P.LSec) : False := by
  obtain ⟨m, hm, hK⟩ := L.exists_all_open hA hI hB
  obtain ⟨n, hn⟩ := MN.exists_bound P.T₀ (fun v n => ∀ g ∈ Ksub Z v n, L.s v g ∈ P.σ)
    (fun v j k h H g hg => H g (Ksub_anti h hg)) fun v hv => L.near v (P.mem_T₀.1 hv).2
  have hM : m * P.lev ≠ 0 := mul_ne_zero hm P.lev_ne
  refine P.false_of_mem_σ hA (l := (m * P.lev) ^ (m + P.lev + n)) (pow_ne_zero _ hM) fun g hg => ?_
  exact L.mem_σ_of_all hA hI
    (hK g (nearRam_of_dvd hM P.lev_ne (dvd_mul_left _ _) (by omega) hg)
      (nearRam_of_dvd hM hm (dvd_mul_right _ _) (by omega) hg))
    (L.s_mem_σ hM (Nat.le_add_left n _) (fun v hv => (P.mem_T₀.1 hv).1.mul_left m) hn hg)

end LSec

end PQ

end CoverPart

end
