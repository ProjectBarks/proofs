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

public import CubicKernel.Base
public import CubicKernel.Metaplectic.Quot
public import CubicKernel.Metaplectic.Gen
public import CubicKernel.AbelianQuotients.Main

@[expose] public section

/-!
# Decomposition of the central extension over the places

The commutator pairing on `G(𝔸_f)` is the sum of the local pairings. If every local
extension splits, the local splittings glue to a splitting over the elements deep at the
ramified places, and comparing it with the global splitting gives a contradiction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero CubicKernel.Defs CubicKernel.Core CubicKernel.Arith
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-! ### Local models -/

/-- A fixed matrix model at a split place. -/
def mdl {v : Place} (hv : ¬ Z.Ram v) : MatModel Z v := (nonempty_model hv).some

theorem mem_KS_iff {v : Place} (M : MatModel Z v) {n : ℕ} {g : Z.Gv v} :
    M.e g ∈ KS v n ↔ g ∈ Ksub Z v n := (M.mem_K n g).trans inK_iff

variable (X) in
/-- The inclusion of `SL₃(ℚ_v)` into `G(𝔸_f)`. -/
def jm {v : Place} (hv : ¬ Z.Ram v) : SL3 (Kv v) →* X.A :=
  (X.incl v).comp (mdl hv).e.symm.toMonoidHom

theorem jm_apply {v : Place} (hv : ¬ Z.Ram v) (g : SL3 (Kv v)) :
    jm X hv g = X.incl v ((mdl hv).e.symm g) := rfl

theorem jm_e {v : Place} (hv : ¬ Z.Ram v) (g : Z.Gv v) : jm X hv ((mdl hv).e g) = X.incl v g := by
  rw [jm_apply, MulEquiv.symm_apply_apply]

theorem jm_inj {v : Place} (hv : ¬ Z.Ram v) : Function.Injective (jm X hv) :=
  (Function.LeftInverse.injective (X.comp_incl v)).comp (mdl hv).e.symm.injective

theorem nofin_Gv {v : Place} (hv : ¬ Z.Ram v) (H : Subgroup (Z.Gv v)) (hH : H.FiniteIndex) :
    H = ⊤ := by
  have := eq_top_of_finiteIndex (H.comap (mdl hv).e.symm.toMonoidHom)
  refine eq_top_iff.2 fun g _ => ?_
  have h : (mdl hv).e g ∈ H.comap (mdl hv).e.symm.toMonoidHom := this ▸ Subgroup.mem_top _
  simpa using h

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

/-- `K_v(ord_v lev)`. -/
def Kl (v : Place) : Subgroup (Z.Gv v) := Ksub Z v (P.lev.factorization v.prime)

theorem mem_Kn_iff {a : X.A} : a ∈ X.Kn P.lev ↔ ∀ v, X.comp v a ∈ P.Kl v :=
  forall_congr' fun _ => inK_iff

theorem incl_mem_Kn {v : Place} {g : Z.Gv v} (h : g ∈ P.Kl v) : X.incl v g ∈ X.Kn P.lev :=
  P.mem_Kn_iff.2 fun w => by
    by_cases hw : w = v
    · subst hw; rwa [X.comp_incl]
    · rw [X.comp_incl_ne v w hw]; exact one_mem _

theorem Kl_eq {v : Place} (h : ¬ v.prime ∣ P.lev) : P.Kl v = Ksub Z v 0 := by
  rw [Kl, Nat.factorization_eq_zero_of_not_dvd h]

/-- The local commutator pairing. -/
def lc (v : Place) (g h : Z.Gv v) : ZMod q := P.cov.cm (X.incl v g) (X.incl v h)

/-- The local Steinberg symbol. -/
def sy [NeZero q] {v : Place} (hv : ¬ Z.Ram v) : (Kv v)ˣ → (Kv v)ˣ → ZMod q :=
  P.cov.sy (jm X hv)

theorem lc_of_Kl {v : Place} {g h : Z.Gv v} (hg : g ∈ P.Kl v) (hh : h ∈ P.Kl v)
    (hc : Commute g h) : P.lc v g h = 0 :=
  P.cm_eq_zero_of_lev (P.incl_mem_Kn hg) (P.incl_mem_Kn hh) (hc.map _)

theorem cm_incl [NeZero q] (hA : X.Api) {v : Place} (hv : ¬ Z.Ram v) (g : Z.Gv v) {a : X.A}
    (ha : X.comp v a = 1) : P.cov.cm (X.incl v g) a = 0 :=
  Cov.cm_eq_zero_of_nofin (nofin_Gv hv) (X.incl v) (fun g => hA.commute v g a ha) g

theorem cm_eq_sum [NeZero q] (hA : X.Api) (T : Finset Place) (hT : ∀ v ∈ T, ¬ Z.Ram v)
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
      Cov.cm_mul_right c3.symm hc, P.cm_incl hA hr _ (comp_cut v b), Cov.cm_swap c3,
      P.cm_incl hA hr _ (comp_cut v a)]
    simp [lc]

/-- **The product formula.** -/
theorem sum_lc [NeZero q] (hA : X.Api) {g h : Z.G} (hgh : Commute g h) (T : Finset Place)
    (hT : ∀ v ∈ T, ¬ Z.Ram v)
    (hK : ∀ v ∉ T, Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v h ∈ P.Kl v) :
    ∑ v ∈ T, P.lc v (Z.toLoc v g) (Z.toLoc v h) = 0 := by
  have := P.cm_eq_sum hA T hT _ _ ((hgh.map X.ι).map X.θ) fun v hv => by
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
    obtain ⟨s, hs, -⟩ := Cov.exists_split (C := P.cov) (jm_inj hv) (h0 v hv)
    have cov : ∀ n, P.lev.factorization v.prime ≤ n → ∀ g ∈ KS v n,
        ∃ e ∈ P.σ, P.cov.θ e = jm X hv g := fun n hn g hg =>
      P.exists_σ (P.incl_mem_Kn (Ksub_anti hn ((mem_KS_iff (mdl hv)).1 (by simpa using hg))))
    obtain ⟨n, hn⟩ := exists_near_mem P.cov (jm X hv) s hs P.σ _ (cov _ le_rfl)
    refine ⟨s.comp (mdl hv).e.toMonoidHom, fun h => absurd h hv, fun _ =>
      ⟨fun g => (hs _).trans (jm_e hv g),
      fun hd g hg => mem_of_KS0 P.cov (jm X hv) s hs P.σ
        (cov 0 (Nat.factorization_eq_zero_of_not_dvd hd).le) ((mem_KS_iff _).2 hg),
      n, fun g hg => hn _ ((mem_KS_iff _).2 hg)⟩⟩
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

variable (L : P.LSec) (hA : X.Api)
include hA

theorem comm {v : Place} (g : Z.Gv v) {f : P.Ext} (hf : ¬ Z.Ram v → X.comp v (P.cov.θ f) = 1) :
    Commute (L.s v g) f := by
  by_cases hr : Z.Ram v
  · rw [L.s_ram v hr]; exact Commute.one_left _
  exact Cov.commute_of_cm (hA.commute v g _ (hf hr)) (L.θ_s v hr g) rfl
    (P.cm_incl hA hr g (hf hr))

omit hA in
theorem comp_s (v w : Place) (g : Z.Gv v) :
    X.comp w (P.cov.θ (L.s v g)) = if w = v ∧ ¬ Z.Ram v then X.comp w (X.incl v g) else 1 := by
  by_cases hr : Z.Ram v
  · simp [hr, L.s_ram v hr]
  rw [L.θ_s v hr]
  by_cases e : w = v
  · simp [e, hr]
  · simp [e, X.comp_incl_ne v w e]

theorem comm' {v w : Place} (h : v ≠ w) (g : Z.Gv v) (g' : Z.Gv w) :
    Commute (L.s v g) (L.s w g') := L.comm hA g fun _ => by rw [comp_s]; simp [h]

/-- The product of the local splittings over `T`. -/
def hd (T : Finset Place) (a : X.A) : P.Ext :=
  T.noncommProd (fun v => L.s v (X.comp v a)) fun _ _ _ _ h => L.comm' hA h _ _

theorem hd_empty (a : X.A) : L.hd hA ∅ a = 1 := rfl

theorem hd_insert {T : Finset Place} {v : Place} (hv : v ∉ T) (a : X.A) :
    L.hd hA (insert v T) a = L.s v (X.comp v a) * L.hd hA T a :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hv

theorem comp_hd (T : Finset Place) (a : X.A) (w : Place) :
    X.comp w (P.cov.θ (L.hd hA T a)) = if w ∈ T ∧ ¬ Z.Ram w then X.comp w a else 1 := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    rw [L.hd_insert hA hv, map_mul, map_mul, ih, comp_s]
    by_cases e : w = v
    · subst e; simp [hv, X.comp_incl]
    · simp [e]

theorem comm_hd {T : Finset Place} (a : X.A) {f : P.Ext}
    (hf : ∀ v ∈ T, ¬ Z.Ram v → X.comp v (P.cov.θ f) = 1) : Commute (L.hd hA T a) f :=
  (Finset.noncommProd_commute _ _ _ _ fun v hv => (L.comm hA _ (hf v hv)).symm).symm

theorem hd_mul (T : Finset Place) (a b : X.A) :
    L.hd hA T (a * b) = L.hd hA T a * L.hd hA T b := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    have c : Commute (L.s v (X.comp v b)) (L.hd hA T a) :=
      L.comm hA _ fun _ => by rw [comp_hd]; simp [hv]
    rw [L.hd_insert hA hv, L.hd_insert hA hv, L.hd_insert hA hv, ih, map_mul, map_mul,
      mul_assoc, ← mul_assoc (L.s v (X.comp v b)), c.eq]
    simp only [mul_assoc]

theorem hd_congr {T : Finset Place} {a b : X.A}
    (h : ∀ v ∈ T, ¬ Z.Ram v → X.comp v a = X.comp v b) : L.hd hA T a = L.hd hA T b :=
  Finset.noncommProd_congr rfl (fun v hv => by
    by_cases hr : Z.Ram v
    · rw [L.s_ram v hr, L.s_ram v hr]
    · rw [h v hv hr]) _

theorem hd_one (T : Finset Place) : L.hd hA T 1 = 1 := by
  induction T using Finset.induction_on with
  | empty => rfl
  | insert v T hv ih => rw [L.hd_insert hA hv, ih, map_one, map_one, one_mul]

/-- The glued splitting over the elements lying in `K(lev)` outside `T`. -/
def glue (T : Finset Place) : Subgroup P.Ext where
  carrier := {e | ∃ f ∈ P.tail T, e = L.hd hA T (P.cov.θ e) * f}
  one_mem' := ⟨1, one_mem _, by rw [map_one, hd_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, e1⟩ ⟨f', hf', e2⟩
    refine ⟨f * f', mul_mem hf hf', ?_⟩
    rw [map_mul, L.hd_mul]
    conv_lhs => rw [e1, e2]
    rw [mul_assoc, ← mul_assoc f, ← (L.comm_hd hA _ fun v hv => (hf.2 v).2 hv).eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro e ⟨f, hf, e1⟩
    have : L.hd hA T (P.cov.θ e⁻¹) = (L.hd hA T (P.cov.θ e))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← L.hd_mul, ← map_mul, inv_mul_cancel, map_one, hd_one])
    refine ⟨f⁻¹, inv_mem hf, ?_⟩
    rw [this]
    conv_lhs => rw [e1]
    rw [_root_.mul_inv_rev, (L.comm_hd hA _ fun v hv => (hf.2 v).2 hv).inv_inv.eq]

theorem mem_glue {T : Finset Place} (a : X.A) {f : P.Ext} (hf : f ∈ P.tail T) :
    L.hd hA T a * f ∈ L.glue hA T := ⟨f, hf, by
  congr 1
  refine L.hd_congr hA fun v hv hr => ?_
  rw [map_mul, map_mul, comp_hd, (hf.2 v).2 hv hr, mul_one]; simp [hv, hr]⟩

theorem inj_glue (T : Finset Place) : P.cov.Inj (L.glue hA T) := by
  rintro t ⟨f, hf, e⟩
  rw [Cov.θ_ι, hd_one, one_mul] at e
  exact P.inj_σ t (e ▸ hf.1)

theorem exists_glue {T : Finset Place} {a : X.A}
    (ha : ∀ v, ¬ (v ∈ T ∧ ¬ Z.Ram v) → X.comp v a ∈ P.Kl v) :
    ∃ e ∈ L.glue hA T, P.cov.θ e = a := by
  have hb : ∀ w, X.comp w ((P.cov.θ (L.hd hA T a))⁻¹ * a) =
      if w ∈ T ∧ ¬ Z.Ram w then 1 else X.comp w a := fun w => by
    rw [map_mul, map_inv, comp_hd]; split_ifs <;> simp
  obtain ⟨f, hf, hf'⟩ := P.exists_σ (P.mem_Kn_iff.2 fun w => by
    rw [hb]; split_ifs with h
    exacts [one_mem _, ha w h])
  refine ⟨_, L.mem_glue hA a (f := f) ⟨hf, fun w => ?_⟩, by rw [map_mul, hf', mul_inv_cancel_left]⟩
  rw [hf', hb]
  split_ifs with h
  exacts [⟨one_mem _, fun _ _ => rfl⟩, ⟨ha w h, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩]

theorem comp_tail {T : Finset Place} {e f : P.Ext} (e1 : e = L.hd hA T (P.cov.θ e) * f)
    {w : Place} (hw : w ∉ T) : X.comp w (P.cov.θ e) = X.comp w (P.cov.θ f) := by
  conv_lhs => rw [e1]
  rw [map_mul, map_mul, comp_hd]; simp [hw]

theorem glue_insert {T : Finset Place} {v : Place} (hv : v ∉ P.T₀) :
    L.glue hA T ≤ L.glue hA (insert v T) := by
  by_cases hT : v ∈ T
  · rw [Finset.insert_eq_of_mem hT]
  rintro e ⟨f, hf, e1⟩
  set c := L.s v (X.comp v (P.cov.θ e)) with hc
  have hcv := L.comp_tail hA e1 hT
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
  have := L.mem_glue hA (P.cov.θ e) hf'
  have c2 : Commute c (L.hd hA T (P.cov.θ e)) := L.comm hA _ fun _ => by rw [comp_hd]; simp [hT]
  rwa [L.hd_insert hA hT, ← hc, c2.eq, mul_assoc, mul_inv_cancel_left, ← e1] at this

theorem glue_union {T : Finset Place} (hT : P.T₀ ⊆ T) (U : Finset Place) :
    L.glue hA T ≤ L.glue hA (U ∪ T) := by
  induction U using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | insert v U _ ih =>
    rw [Finset.insert_union]
    by_cases hv : v ∈ P.T₀
    · rwa [Finset.insert_eq_of_mem (Finset.mem_union_right _ (hT hv))]
    exact ih.trans (L.glue_insert hA hv)

/-- The glued splitting over all elements lying in `K(lev)` at the ramified places. -/
def all : Subgroup P.Ext where
  carrier := {e | ∃ T, P.T₀ ⊆ T ∧ e ∈ L.glue hA T}
  one_mem' := ⟨_, subset_rfl, one_mem _⟩
  mul_mem' := fun ⟨T, hT, he⟩ ⟨U, hU, hf⟩ =>
    ⟨U ∪ T, hT.trans Finset.subset_union_right, mul_mem (L.glue_union hA hT U he)
      (Finset.union_comm T U ▸ L.glue_union hA hU T hf)⟩
  inv_mem' := fun ⟨T, hT, he⟩ => ⟨T, hT, inv_mem he⟩

theorem inj_all : P.cov.Inj (L.all hA) := fun t ⟨T, _, h⟩ => L.inj_glue hA T t h

theorem exists_all {g : Z.G} (hg : AM.Dm P.lev (val g - 1)) :
    ∃ e ∈ L.all hA, P.cov.θ e = X.θ (X.ι g) := by
  have hr : ∀ v, Z.Ram v → Z.toLoc v g ∈ P.Kl v ∧ Z.toLoc v g ∈ P.Kl v := fun v hv => by
    have := hg v hv
    rw [map_sub, map_one] at this
    exact and_self_iff.2 (Ksub_anti (Nat.factorization_lt _ P.lev_ne).le this)
  obtain ⟨T, hT, hT₀, hK⟩ := P.exists_supp hr P.T₀
  obtain ⟨e, he, he'⟩ := L.exists_glue hA (T := T) (a := X.θ (X.ι g)) fun v hv => by
    rw [X.θ_ι]; exact (hK v fun h => hv ⟨h, hT v h⟩).1
  exact ⟨e, ⟨T, fun v hv => hT₀ v hv (P.mem_T₀.1 hv).2, he⟩, he'⟩

omit [NeZero q] hA in
theorem mem_of_pow {M k : ℕ} (hM : M ≠ 0) {g : Z.G} (hg : X.θ (X.ι g) ∈ X.Kn (M ^ k))
    {v : Place} (hv : v.prime ∣ M) : Z.toLoc v g ∈ Ksub Z v k := by
  have h1 : Z.toLoc v g ∈ Ksub Z v ((M ^ k).factorization v.prime) := by
    rw [← X.θ_ι g v]; exact inK_iff.1 (hg v)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
  exact Ksub_anti (Nat.le_mul_of_pos_right _ ((prime_prime v).factorization_pos_of_dvd hM hv)) h1

theorem comm_mem {a b : Z.G} (ha : AM.Dm P.lev (val a - 1)) (hb : AM.Dm P.lev (val b - 1)) :
    P.gl (AM.cm a b) ∈ L.all hA := by
  obtain ⟨e, he, he'⟩ := L.exists_all hA ha
  obtain ⟨f, hf, hf'⟩ := L.exists_all hA hb
  rw [AM.cm, map_mul, map_mul, map_mul, map_inv, map_inv,
    Cov.comm_eq_comm (C := P.cov) (e' := e) (f' := f) he'.symm hf'.symm]
  exact mul_mem (mul_mem (mul_mem he hf) (inv_mem he)) (inv_mem hf)

theorem pow_mem' {a : Z.G} (ha : AM.Dm P.lev (val a - 1)) : P.gl (a ^ q) ∈ L.all hA := by
  obtain ⟨e, he, he'⟩ := L.exists_all hA ha
  rw [map_pow, Cov.pow_eq_pow (C := P.cov) (f := e) he'.symm]
  exact pow_mem he q

theorem mem_σ_of_all {e : P.Ext} (he : e ∈ L.all hA)
    (h : ∀ v, L.s v (X.comp v (P.cov.θ e)) ∈ P.σ) : e ∈ P.σ := by
  obtain ⟨T, -, f, hf, e1⟩ := he
  rw [e1]
  exact mul_mem (Subgroup.noncommProd_mem _ _ fun v _ => h v) hf.1

omit [NeZero q] hA in
theorem dm_of_pow {M k m : ℕ} (hM : M ≠ 0) (hk : m ≤ k) (hM2 : ∀ v, Z.Ram v → v.prime ∣ M)
    {g : Z.G} (hg : X.θ (X.ι g) ∈ X.Kn (M ^ k)) : AM.Dm m (val g - 1) := fun v hv => by
  have h1 := mem_Ksub.1 (Ksub_anti hk (mem_of_pow hM hg (hM2 v hv)))
  change Dp v m (Z.loc v (val g - 1))
  rw [map_sub, map_one]
  exact h1

omit hA in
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
      rw [← X.θ_ι g v]; exact inK_iff.1 (hg v)
    exact L.mem v hr (fun hd => hv (P.mem_T₀.2 ⟨hd, hr⟩)) _ (Ksub_anti (Nat.zero_le _) h1)

theorem exists_all_open : ∃ m, ∀ g : Z.G, AM.Dm m (val g - 1) → P.gl g ∈ L.all hA := by
  obtain ⟨m, hm⟩ := AM.abelian_open (Z := Z) P.lev P.prime.ne_zero
  exact ⟨m, hm ((L.all hA).comap P.gl) (fun a b => L.comm_mem hA) fun a => L.pow_mem' hA⟩

omit [NeZero q] hA in
theorem exists_mod : ∃ M : ℕ, M ≠ 0 ∧ (∀ v ∈ P.T₀, v.prime ∣ M) ∧
      ∀ v, Z.Ram v → v.prime ∣ M :=
    ⟨(∏ v ∈ P.T₀, v.prime) * AM.md Z,
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => (prime_prime v).ne_zero) AM.md_ne,
      fun v hv => Dvd.dvd.mul_right (Finset.dvd_prod_of_mem Place.prime hv) _,
      fun v hv => Dvd.dvd.mul_left (AM.dvd_md.2 hv) _⟩

/-- If every local extension splits, the extension is absurd. -/
theorem false (L : P.LSec) : False := by
  obtain ⟨m, hK⟩ := L.exists_all_open hA
  obtain ⟨n, hn⟩ := BN.exists_bound P.T₀ (fun v n => ∀ g ∈ Ksub Z v n, L.s v g ∈ P.σ)
    (fun v j k h H g hg => H g (Ksub_anti h hg)) fun v hv => L.near v (P.mem_T₀.1 hv).2
  obtain ⟨M, hM, hM1, hM2⟩ := exists_mod (P := P)
  refine P.false_of_mem_σ hA (l := M ^ (m + n)) (pow_ne_zero _ hM) fun g hg => ?_
  exact L.mem_σ_of_all hA (hK g (dm_of_pow hM (Nat.le_add_right m n) hM2 hg))
    (L.s_mem_σ hM (Nat.le_add_left n m) hM1 hn hg)

end LSec

end PQ

end CubicKernel.Layers.NC

end
