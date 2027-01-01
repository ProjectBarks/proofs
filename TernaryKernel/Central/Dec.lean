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

public import TernaryKernel.Central.Quot
public import TernaryKernel.Witness.Orders

/-!
# Decomposition of the central extension over the places

Outside a finite set `B` of bad places the cover splits over `K_v`. The commutator pairing
on global elements deep on `B` is the sum of the local pairings. Local splittings outside
`B` glue to a splitting over the elements deep on `B`, and comparing it with the global
splitting gives a contradiction.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace CoreLib.NC

open TernaryKernel CoreLib
open OrbitLib (Ksub mem_Ksub prime_prime finite_dvd)
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

theorem ksub_anti {v : Place} {m n : ℕ} (h : m ≤ n) {g : Z.Gv v} (hg : g ∈ Ksub v Z n) :
    g ∈ Ksub v Z m := OrbitLib.LDp.mono hg (Int.ofNat_le.2 h)

/-- The places where `a` is not integral. -/
def suppA (a : X.A) : Finset Place := ((X.range fun v => X.comp v a).1 ⟨a, fun _ => rfl⟩).toFinset

theorem mem_of_notMem_suppA {a : X.A} {v : Place} (h : v ∉ suppA a) :
    X.comp v a ∈ Ksub v Z 0 := not_not.1 fun h' => h ((Set.Finite.mem_toFinset _).2 h')

theorem incl_inj (v : Place) : Function.Injective (X.incl v) :=
  Function.LeftInverse.injective (X.comp_incl v)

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

/-- The setting of the decomposition. -/
structure Ctx (P : PQ X q) where
  api : X.Api
  simple : LocSimple Z
  /-- The bad places. -/
  B : Finset Place
  lev : ∀ v, v.prime ∣ P.lev → v ∈ B

namespace Ctx

variable {P : PQ X q} (D : Ctx P)

/-- A depth dominating the level. -/
def m : ℕ := D.B.sup fun v => P.lev.factorization v.prime

theorem mem_Kn {a : X.A} (hB : ∀ v ∈ D.B, X.comp v a ∈ Ksub v Z D.m)
    (h : ∀ v ∉ D.B, X.comp v a ∈ Ksub v Z 0) : a ∈ X.Kn P.lev := fun v => by
  change X.comp v a ∈ Ksub v Z (P.lev.factorization v.prime)
  by_cases hv : v ∈ D.B
  · have hm : P.lev.factorization v.prime ≤ D.m :=
      Finset.le_sup (f := fun v : Place => P.lev.factorization v.prime) hv
    exact ksub_anti hm (hB v hv)
  · rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hv (D.lev v hd)]; exact h v hv

theorem exists_σ {v : Place} (hv : v ∉ D.B) {g : Z.Gv v} (hg : g ∈ Ksub v Z 0) :
    ∃ e ∈ P.σ, P.cov.θ e = X.incl v g :=
  P.exists_σ (D.mem_Kn (fun w hw => by
    rw [X.comp_incl_ne v w fun e => hv (e ▸ hw)]; exact one_mem _) fun w _ => by
    by_cases e : w = v
    · subst e; rwa [X.comp_incl]
    · rw [X.comp_incl_ne v w e]; exact one_mem _)

/-- The local commutator pairing. -/
def lc (D : Ctx P) (v : Place) (g h : Z.Gv v) : ZMod q := P.cov.cm (X.incl v g) (X.incl v h)

theorem lc_eq_zero {v : Place} (hv : v ∉ D.B) {g h : Z.Gv v} (hg : g ∈ Ksub v Z 0)
    (hh : h ∈ Ksub v Z 0) (hc : Commute g h) : D.lc v g h = 0 := by
  obtain ⟨e, he, he'⟩ := D.exists_σ hv hg
  obtain ⟨f, hf, hf'⟩ := D.exists_σ hv hh
  rw [lc, ← he', ← hf']
  exact P.inj_σ.cm_eq_zero he hf (by rw [he', hf']; exact hc.map _)

include D in
theorem cm_incl {v : Place} (g : Z.Gv v) {a : X.A} (ha : X.comp v a = 1) :
    P.cov.cm (X.incl v g) a = 0 :=
  have := P.nz
  Cov.cm_eq_zero_of_nofin (D.simple v) (X.incl v) (fun g => D.api.commute v g a ha) g

/-- `a` is deep on the bad places. -/
def Dp (a : X.A) : Prop := ∀ v ∈ D.B, X.comp v a ∈ Ksub v Z D.m

variable {D}

theorem Dp.mul {a b : X.A} (ha : D.Dp a) (hb : D.Dp b) : D.Dp (a * b) := fun v hv => by
  rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)

theorem Dp.cut {a : X.A} (ha : D.Dp a) (v : Place) : D.Dp (cut v a) := fun w hw => by
  by_cases e : w = v
  · subst e; rw [comp_cut]; exact one_mem _
  · rw [comp_cut_ne e]; exact ha w hw

/-- The commutator pairing is the sum of the local pairings. -/
theorem cm_eq_sum (T : Finset Place) {a b : X.A} (hab : Commute a b) (ha : D.Dp a)
    (hb : D.Dp b) (hK : ∀ v ∉ T, X.comp v a ∈ Ksub v Z 0 ∧ X.comp v b ∈ Ksub v Z 0) :
    P.cov.cm a b = ∑ v ∈ T, D.lc v (X.comp v a) (X.comp v b) := by
  induction T using Finset.induction_on generalizing a b with
  | empty =>
    exact P.cm_eq_zero_of_lev (D.mem_Kn ha fun v _ => (hK v (by simp)).1)
      (D.mem_Kn hb fun v _ => (hK v (by simp)).2) hab
  | insert v T hv ih =>
    have hc : Commute (X.comp v a) (X.comp v b) := hab.map _
    have c1 : Commute (X.incl v (X.comp v a)) (X.incl v (X.comp v b)) := hc.map _
    have c2 : Commute (X.incl v (X.comp v a)) (cut v b) :=
      D.api.commute v _ _ (comp_cut v b)
    have c3 : Commute (cut v a) (X.incl v (X.comp v b)) :=
      (D.api.commute v _ _ (comp_cut v a)).symm
    have c4 := commute_cut (v := v) hab
    have e : P.cov.cm a b = D.lc v (X.comp v a) (X.comp v b) +
        P.cov.cm (cut v a) (cut v b) := by
      conv_lhs => rw [← incl_mul_cut v a, ← incl_mul_cut v b]
      rw [Cov.cm_mul_left (c1.mul_right c2) (c3.mul_right c4), Cov.cm_mul_right c1 c2,
        Cov.cm_mul_right c3 c4, D.cm_incl _ (comp_cut v b), Cov.cm_swap c3.symm,
        D.cm_incl _ (comp_cut v a)]
      simp [lc]
    rw [e, Finset.sum_insert hv, ih c4 (ha.cut v) (hb.cut v) fun w hw => ?_]
    · congr 1
      exact Finset.sum_congr rfl fun w hw => by
        have : w ≠ v := fun e => hv (e ▸ hw)
        rw [comp_cut_ne this, comp_cut_ne this]
    · by_cases e : w = v
      · subst e; simp [comp_cut]
      · rw [comp_cut_ne e, comp_cut_ne e]; exact hK w (by simp [e, hw])

variable (D)

/-- The local pairing on global elements. -/
def gc (v : Place) (g h : Z.G) : ZMod q :=
  if v ∈ D.B then 0 else D.lc v (Z.toLoc v g) (Z.toLoc v h)

theorem gc_of {v : Place} (hv : v ∉ D.B) (g h : Z.G) :
    D.gc v g h = D.lc v (Z.toLoc v g) (Z.toLoc v h) := ite_eq_right hv

theorem gc_bad {v : Place} (hv : v ∈ D.B) (g h : Z.G) : D.gc v g h = 0 := ite_eq_left hv

theorem gc_eq_zero {v : Place} {g h : Z.G} (hg : Z.toLoc v g ∈ Ksub v Z 0)
    (hh : Z.toLoc v h ∈ Ksub v Z 0) (hc : Commute g h) : D.gc v g h = 0 := by
  by_cases hv : v ∈ D.B
  · exact D.gc_bad hv g h
  · rw [D.gc_of hv]; exact D.lc_eq_zero hv hg hh (hc.map _)

variable {D}

theorem dp_of {g : Z.G} (hg : DeepOn Z D.B D.m g) : D.Dp (X.θ (X.ι g)) := fun v hv => by
  rw [X.θ_ι]; exact hg v hv

/-- **The product formula.** -/
theorem sum_gc {g h : Z.G} (hg : DeepOn Z D.B D.m g) (hh : DeepOn Z D.B D.m h)
    (hc : Commute g h) (T : Finset Place)
    (hT : ∀ v ∉ T, Z.toLoc v g ∈ Ksub v Z 0 ∧ Z.toLoc v h ∈ Ksub v Z 0) :
    ∑ v ∈ T, D.gc v g h = 0 := by
  have e := cm_eq_sum (T.filter (· ∉ D.B)) (hc.map (X.θ.comp X.ι)) (dp_of hg) (dp_of hh)
    fun v hv => by
      simp only [MonoidHom.comp_apply, X.θ_ι]
      by_cases hB : v ∈ D.B
      · exact ⟨ksub_anti (Nat.zero_le _) (hg v hB), ksub_anti (Nat.zero_le _) (hh v hB)⟩
      · exact hT v fun h' => hv (Finset.mem_filter.2 ⟨h', hB⟩)
  rw [show P.cov.cm ((X.θ.comp X.ι) g) ((X.θ.comp X.ι) h) = 0 from
    Cov.cm_of_commute (C := P.cov) (hc.map P.gl)] at e
  rw [e, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => by
    by_cases hB : v ∈ D.B
    · simp [hB, gc]
    · simp [hB, gc, X.θ_ι]

/-! ## Gluing local splittings -/

variable (D) in
/-- Splittings of the extension over `G_v` for `v ∉ B`. -/
structure LSec where
  s : ∀ v, Z.Gv v →* P.Ext
  bad : ∀ v ∈ D.B, ∀ g, s v g = 1
  θ_s : ∀ v ∉ D.B, ∀ g, P.cov.θ (s v g) = X.incl v g
  mem : ∀ v ∉ D.B, ∀ g ∈ Ksub v Z 0, s v g ∈ P.σ

theorem nonempty_lsec (h : ∀ v ∉ D.B, ∃ s : Z.Gv v →* P.Ext,
    (∀ g, P.cov.θ (s g) = X.incl v g) ∧ ∀ g ∈ Ksub v Z 0, s g ∈ P.σ) :
    Nonempty D.LSec := by
  choose s hs using h
  exact ⟨⟨fun v => if hv : v ∈ D.B then 1 else s v hv, fun v hv g => by simp [hv],
    fun v hv g => by rw [dite_eq_right hv]; exact (hs v hv).1 g,
    fun v hv g hg => by rw [dite_eq_right hv]; exact (hs v hv).2 g hg⟩⟩

namespace LSec

variable (L : D.LSec)

theorem comm {v : Place} (g : Z.Gv v) {f : P.Ext} (hf : v ∉ D.B → X.comp v (P.cov.θ f) = 1) :
    Commute (L.s v g) f := by
  by_cases hr : v ∈ D.B
  · rw [L.bad v hr]; exact Commute.one_left _
  exact Cov.commute_of_cm (D.api.commute v g _ (hf hr)) (L.θ_s v hr g) rfl
    (D.cm_incl g (hf hr))

theorem comm' {v w : Place} (h : v ≠ w) (g : Z.Gv v) (g' : Z.Gv w) :
    Commute (L.s v g) (L.s w g') := L.comm g fun _ => by
  by_cases hr : w ∈ D.B
  · rw [L.bad w hr, map_one, map_one]
  · rw [L.θ_s w hr]; exact X.comp_incl_ne w v h _

/-- The product of the local splittings over `T`. -/
def hd (T : Finset Place) (a : X.A) : P.Ext :=
  T.noncommProd (fun v => L.s v (X.comp v a)) fun _ _ _ _ h => L.comm' h _ _

theorem hd_empty (a : X.A) : L.hd ∅ a = 1 := rfl

theorem hd_insert {T : Finset Place} {v : Place} (hv : v ∉ T) (a : X.A) :
    L.hd (insert v T) a = L.s v (X.comp v a) * L.hd T a :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hv

theorem comp_hd (T : Finset Place) (a : X.A) (w : Place) :
    X.comp w (P.cov.θ (L.hd T a)) = if w ∈ T ∧ w ∉ D.B then X.comp w a else 1 := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    rw [L.hd_insert hv, map_mul, map_mul, ih]
    by_cases hr : v ∈ D.B
    · rw [L.bad v hr, map_one, map_one, one_mul]
      by_cases e : w = v
      · subst e; simp [hr]
      · simp [e]
    rw [L.θ_s v hr]
    by_cases e : w = v
    · subst e; simp [hv, hr, X.comp_incl]
    · simp [e, X.comp_incl_ne v w e]

theorem comm_hd {T : Finset Place} (a : X.A) {f : P.Ext}
    (hf : ∀ v ∈ T, v ∉ D.B → X.comp v (P.cov.θ f) = 1) : Commute (L.hd T a) f :=
  (Finset.noncommProd_commute _ _ _ _ fun v hv => (L.comm _ (hf v hv)).symm).symm

theorem hd_mul (T : Finset Place) (a b : X.A) :
    L.hd T (a * b) = L.hd T a * L.hd T b := by
  induction T using Finset.induction_on with
  | empty => simp [hd_empty]
  | insert v T hv ih =>
    have c : Commute (L.s v (X.comp v b)) (L.hd T a) :=
      L.comm _ fun _ => by rw [comp_hd]; simp [hv]
    rw [L.hd_insert hv, L.hd_insert hv, L.hd_insert hv, ih, map_mul, map_mul,
      mul_assoc, ← mul_assoc (L.s v (X.comp v b)), c.eq]
    simp only [mul_assoc]

theorem hd_congr {T : Finset Place} {a b : X.A}
    (h : ∀ v ∈ T, v ∉ D.B → X.comp v a = X.comp v b) : L.hd T a = L.hd T b :=
  Finset.noncommProd_congr rfl (fun v hv => by
    by_cases hr : v ∈ D.B
    · rw [L.bad v hr, L.bad v hr]
    · rw [h v hv hr]) _

/-- The part of `a` carried by the splitting over `K(lev)`. -/
def tl (T : Finset Place) (a : X.A) : X.A := (P.cov.θ (L.hd T a))⁻¹ * a

theorem comp_tl (T : Finset Place) (a : X.A) (w : Place) :
    X.comp w (L.tl T a) = if w ∈ T ∧ w ∉ D.B then 1 else X.comp w a := by
  rw [tl, map_mul, map_inv, comp_hd]; split_ifs <;> simp

theorem tl_mul (T : Finset Place) (a b : X.A) :
    L.tl T (a * b) = L.tl T a * L.tl T b := X.ext _ _ fun w => by
  simp only [map_mul, comp_tl]; split_ifs <;> simp

/-- `a` is deep on `B` and integral outside `B ∪ T`. -/
def Ad (L : D.LSec) (T : Finset Place) (a : X.A) : Prop :=
  D.Dp a ∧ ∀ v ∉ T, X.comp v a ∈ Ksub v Z 0

variable {L}

theorem Ad.mono {T T' : Finset Place} {a : X.A} (h : L.Ad T a) (hT : T ⊆ T') : L.Ad T' a :=
  ⟨h.1, fun v hv => h.2 v fun h' => hv (hT h')⟩

theorem Ad.mul {T : Finset Place} {a b : X.A} (ha : L.Ad T a) (hb : L.Ad T b) :
    L.Ad T (a * b) := ⟨ha.1.mul hb.1, fun v hv => by
  rw [map_mul]; exact mul_mem (ha.2 v hv) (hb.2 v hv)⟩

theorem Ad.tl_mem {T : Finset Place} {a : X.A} (h : L.Ad T a) : L.tl T a ∈ X.Kn P.lev :=
  D.mem_Kn (fun v hv => by rw [comp_tl]; simpa [hv] using h.1 v hv) fun v hv => by
    rw [comp_tl]; split_ifs with h'
    · exact one_mem _
    · exact h.2 v fun h'' => h' ⟨h'', hv⟩

variable (L)

/-- The lift in `σ`. -/
def sl (L : D.LSec) (a : X.A) : P.Ext := if h : a ∈ X.Kn P.lev then (P.exists_σ h).choose else 1

theorem sl_spec {a : X.A} (h : a ∈ X.Kn P.lev) : L.sl a ∈ P.σ ∧ P.cov.θ (L.sl a) = a := by
  rw [sl, dite_eq_left h]; exact (P.exists_σ h).choose_spec

/-- The glued splitting attached to `T`. -/
def glue (T : Finset Place) (a : X.A) : P.Ext := L.hd T a * L.sl (L.tl T a)

variable {L}

theorem θ_glue {T : Finset Place} {a : X.A} (h : L.Ad T a) : P.cov.θ (L.glue T a) = a := by
  rw [glue, map_mul, (L.sl_spec h.tl_mem).2, tl, mul_inv_cancel_left]

theorem glue_mul {T : Finset Place} {a b : X.A} (ha : L.Ad T a) (hb : L.Ad T b) :
    L.glue T (a * b) = L.glue T a * L.glue T b := by
  obtain ⟨h1, h1'⟩ := L.sl_spec ha.tl_mem
  obtain ⟨h2, h2'⟩ := L.sl_spec hb.tl_mem
  obtain ⟨h3, h3'⟩ := L.sl_spec (ha.mul hb).tl_mem
  rw [tl_mul] at h3 h3'
  have c : Commute (L.hd T b) (L.sl (L.tl T a)) :=
    L.comm_hd b fun v hv hr => by rw [h1', comp_tl]; simp [hv, hr]
  rw [glue, glue, glue, hd_mul, tl_mul,
    P.inj_σ.eq h3 (mul_mem h1 h2) (by rw [h3', map_mul, h1', h2']), mul_assoc,
    ← mul_assoc (L.hd T b), c.eq]
  simp only [mul_assoc]

theorem glue_insert {T : Finset Place} {v : Place} {a : X.A} (h : L.Ad T a) :
    L.glue (insert v T) a = L.glue T a := by
  by_cases hv : v ∈ T
  · rw [Finset.insert_eq_of_mem hv]
  have h' : L.Ad (insert v T) a := h.mono (Finset.subset_insert _ _)
  have hmem : L.s v (X.comp v a) ∈ P.σ := by
    by_cases hr : v ∈ D.B
    · rw [L.bad v hr]; exact one_mem _
    · exact L.mem v hr _ (h.2 v hv)
  have c : Commute (L.s v (X.comp v a)) (L.hd T a) :=
    L.comm _ fun _ => by rw [comp_hd]; simp [hv]
  have e : L.glue (insert v T) a =
      L.hd T a * (L.s v (X.comp v a) * L.sl (L.tl (insert v T) a)) := by
    rw [glue, L.hd_insert hv, c.eq, mul_assoc]
  have := (θ_glue h').trans (θ_glue h).symm
  rw [e, map_mul P.cov.θ (L.hd T a), glue, map_mul P.cov.θ (L.hd T a)] at this
  rw [e, glue, P.inj_σ.eq (mul_mem hmem (L.sl_spec h'.tl_mem).1)
    (L.sl_spec h.tl_mem).1 (mul_left_cancel this)]

theorem glue_union {T U : Finset Place} {a : X.A} (h : L.Ad T a) :
    L.glue (T ∪ U) a = L.glue T a := by
  induction U using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert v U _ ih =>
    rw [Finset.union_insert, glue_insert (h.mono Finset.subset_union_left), ih]

theorem glue_congr {T T' : Finset Place} {a : X.A} (h : L.Ad T a) (h' : L.Ad T' a) :
    L.glue T a = L.glue T' a := by
  rw [← glue_union (U := T') h, Finset.union_comm, glue_union h']

variable (L)

/-- The difference between the global splitting and the glued splitting. -/
def δ (g : Z.G) : ZMod q := P.cov.df (P.gl g) (L.glue (suppA (X.θ (X.ι g))) (X.θ (X.ι g)))

variable {L}

theorem ad_supp {g : Z.G} (hg : DeepOn Z D.B D.m g) :
    L.Ad (suppA (X.θ (X.ι g))) (X.θ (X.ι g)) := ⟨dp_of hg, fun _ => mem_of_notMem_suppA⟩

theorem δ_spec {T : Finset Place} {g : Z.G} (h : L.Ad T (X.θ (X.ι g))) :
    P.gl g = P.cov.ι (L.δ g) * L.glue T (X.θ (X.ι g)) := by
  have h' : L.Ad (suppA (X.θ (X.ι g))) (X.θ (X.ι g)) := ⟨h.1, fun _ => mem_of_notMem_suppA⟩
  rw [glue_congr h h']
  exact Cov.df_spec (θ_glue h').symm

theorem δ_mul {g h : Z.G} (hg : DeepOn Z D.B D.m g) (hh : DeepOn Z D.B D.m h) :
    L.δ (g * h) = L.δ g + L.δ h := by
  have ha := (ad_supp (L := L) hg).mono (T' := _ ∪ suppA (X.θ (X.ι h)))
    Finset.subset_union_left
  have hb := (ad_supp (L := L) hh).mono (T' := suppA (X.θ (X.ι g)) ∪ _)
    Finset.subset_union_right
  have hab : L.Ad (suppA (X.θ (X.ι g)) ∪ suppA (X.θ (X.ι h))) (X.θ (X.ι (g * h))) := by
    rw [map_mul, map_mul]; exact ha.mul hb
  refine P.cov.ι_inj (mul_right_cancel ((δ_spec hab).symm.trans ?_))
  rw [map_mul, δ_spec ha, δ_spec hb, mul_assoc, Cov.mul_ι, Cov.ι_ι, map_mul, map_mul,
    glue_mul ha hb]

/-- Local splittings outside `B` contradict the existence of the extension. -/
theorem false (L : D.LSec) (hS : SemiAb Z) : False := by
  obtain ⟨n, hn⟩ := hS D.B D.m q P.prime L.δ fun g h hg hh => δ_mul hg hh
  let k := max D.m n
  have hl : (∏ v ∈ D.B, v.prime ^ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (prime_prime v).ne_zero
  refine P.false_of_mem_σ D.api hl fun g hg => ?_
  have hd : ∀ v ∈ D.B, Z.toLoc v g ∈ Ksub v Z k := fun v hv => by
    have := hg v
    rw [X.θ_ι] at this
    have hk : k ≤ (∏ v ∈ D.B, v.prime ^ k).factorization v.prime :=
      ((prime_prime v).pow_dvd_iff_le_factorization hl).1
        (Finset.dvd_prod_of_mem (fun v : Place => v.prime ^ k) hv)
    exact ksub_anti hk this
  have ha : L.Ad ∅ (X.θ (X.ι g)) :=
    ⟨fun v hv => ksub_anti (le_max_left _ _) (by rw [X.θ_ι]; exact hd v hv),
      fun v _ => ksub_anti (Nat.zero_le _) (hg v)⟩
  change P.gl g ∈ P.σ
  rw [δ_spec ha, hn g fun v hv => ksub_anti (le_max_right _ _) (hd v hv), Cov.ι_zero, one_mul,
    glue, hd_empty, one_mul]
  exact (L.sl_spec ha.tl_mem).1

end LSec

end Ctx

end CoreLib.NC

end
