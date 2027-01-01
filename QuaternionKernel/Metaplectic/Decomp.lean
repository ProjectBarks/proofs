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

public import QuaternionKernel.Metaplectic.Cover

/-!
# Decomposition of the global cocycle

Outside a finite set `B` of bad places the cover carries the local data of `LocExt`. For
`g ∈ G(k)` close to `1` on `B` we compare the global splitting with the product of the
local sections: `ι g = emb (δ g) * sec g`. Then `δ (g h) = δ g + δ h + ∑ coc_v g h`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open QuaternionKernel QuaternionKernel.Group Inputs NumberField IsDedekindDomain


namespace Metaplectic

noncomputable section

open Classical

section Places

variable {k : Type} [Field k] [NumberField k]

theorem finite_dvd {b : 𝓞 k} (hb : b ≠ 0) : {v : Place k | b ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (span_ne_bot hb)).subset fun _ hv => Ideal.dvd_span_singleton.2 hv

theorem finite_not_good {q : ℕ} (hq : q ≠ 0) : {v : Place k | ¬ Good q v}.Finite := by
  refine (finite_dvd (b := ((24 * q : ℕ) : 𝓞 k)) (Nat.cast_ne_zero.2 (by omega))).subset
    fun v hv => ?_
  have key : ∀ n : ℕ, (n : 𝓞 k) ∈ v.asIdeal → n ∣ 24 * q →
      ((24 * q : ℕ) : 𝓞 k) ∈ v.asIdeal := fun n hn hd => by
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hn
  by_contra hn
  refine hv ⟨fun h => hn (key 2 (by exact_mod_cast h) (Dvd.dvd.mul_right (by norm_num) _)),
    fun h => hn (key q h (Dvd.intro_left _ rfl)), not_lt.1 fun h => hn ?_⟩
  have h0 : resCard v ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  refine key _ (Ideal.absNorm_mem v.asIdeal) (Dvd.dvd.mul_right ?_ _)
  change resCard v ∣ 24
  interval_cases resCard v <;> omega

end Places

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-! ## Components indexed by places -/

/-- The component at `v`, and `1` for `v ∈ S`. -/
def cmp (v : Place Z.k) (a : X.A) : Z.Gv v := if h : v ∈ Z.S then 1 else X.comp ⟨v, h⟩ a

/-- The inclusion at `v`, and `1` for `v ∈ S`. -/
def inc (v : Place Z.k) (g : Z.Gv v) : X.A := if h : v ∈ Z.S then 1 else X.incl ⟨v, h⟩ g

theorem cmp_out (v : Z.Out) (a : X.A) : cmp v.1 a = X.comp v a := dite_eq_right v.2

theorem inc_out (v : Z.Out) (g : Z.Gv v.1) : inc v.1 g = X.incl v g := dite_eq_right v.2

theorem cmp_mul (v : Place Z.k) (a b : X.A) : cmp v (a * b) = cmp v a * cmp v b := by
  unfold cmp; split_ifs <;> simp

theorem cmp_ι {v : Place Z.k} (hv : v ∉ Z.S) (g : Z.G) : cmp v (X.θ (X.ι g)) = Z.toLoc v g :=
  (cmp_out ⟨v, hv⟩ _).trans (X.θ_ι g _)

theorem incl_inj (v : Z.Out) : Function.Injective (X.incl v) :=
  Function.LeftInverse.injective (X.comp_incl v)

namespace PrimeQuot

variable (P : PrimeQuot X q)

/-- The cover over `G(A_S)`. -/
abbrev cov : Cover X.A X.A q := P.cover (MonoidHom.id _) Function.injective_id

/-- The cover over `G_v`. -/
abbrev lcov (v : Z.Out) : Cover (Z.Gv v.1) X.A q := P.cover (X.incl v) (incl_inj v)

/-- The splitting subgroup in `Ĝ/N`. -/
abbrev σ : Subgroup P.Ext := P.op.map P.π

theorem eq_σ {e f : P.Ext} (h : P.proj e = P.proj f) (he : e ∈ P.σ) (hf : f ∈ P.σ) : e = f :=
  Cv.eq_of_mem_σ (C := P.cov) h he hf

theorem emb_ι (a b : ZMod q) (e : P.Ext) : P.emb a * (P.emb b * e) = P.emb (a + b) * e :=
  Cv.ι_ι P.cov a b e

theorem mul_emb (a : ZMod q) (e f : P.Ext) : e * (P.emb a * f) = P.emb a * (e * f) :=
  Cv.mul_ι P.cov a e f

theorem emb_zero : P.emb 0 = 1 := Cv.ι_zero P.cov

/-- The splitting over `K(lev)`. -/
def sl (a : X.A) : P.Ext := if h : a ∈ Kl X P.lev then (P.cover_σ h).choose else 1

theorem sl_spec {a : X.A} (h : a ∈ Kl X P.lev) : P.sl a ∈ P.σ ∧ P.proj (P.sl a) = a := by
  rw [sl, dite_eq_left h]; exact (P.cover_σ h).choose_spec

theorem sl_mul {a b : X.A} (ha : a ∈ Kl X P.lev) (hb : b ∈ Kl X P.lev) :
    P.sl a * P.sl b = P.sl (a * b) := by
  obtain ⟨h1, h1'⟩ := P.sl_spec ha
  obtain ⟨h2, h2'⟩ := P.sl_spec hb
  obtain ⟨h3, h3'⟩ := P.sl_spec (mul_mem ha hb)
  exact P.eq_σ (by rw [map_mul, h1', h2', h3']) (mul_mem h1 h2) h3

/-- Lifts over a split factor commute with lifts over its complement. -/
theorem commute_inc {v : Z.Out} (hv : ¬ Z.Ram v.1) {g : Z.Gv v.1} {e f : P.Ext}
    (he : P.proj e = X.incl v g) (hf : X.comp v (P.proj f) = 1) : Commute e f :=
  have : NeZero q := ⟨P.prime.ne_zero⟩
  Cv.commute_of_nofin (C := P.lcov v) (noFiniteIndex_Gv Z.toAlg hv)
    (fun g => commute_incl g hf) he

end PrimeQuot

/-- The local data at the good places. -/
structure Dec (P : PrimeQuot X q) where
  /-- The bad places. -/
  B : Finset (Place Z.k)
  out : ∀ v ∈ B, v ∉ Z.S
  ram : ∀ v, Z.Ram v → v ∈ B
  good : ∀ v, v ∉ Z.S → v ∉ B → Good q v ∧ expo v P.lev.1 = 0
  /-- A depth dominating the level. -/
  m : ℕ
  hm : ∀ v ∈ B, expo v P.lev.1 ≤ m
  L : ∀ v : Z.Out, v.1 ∉ B → LocData Z v.1 (P.lcov v)

theorem nonempty_dec (P : PrimeQuot X q) (hB : Bg Z) (hL : LocExt Z) : Nonempty (Dec P) := by
  have hfin : {v : Place Z.k | v ∉ Z.S ∧ (Z.Ram v ∨ ¬ Good q v ∨ P.lev.1 ≤ v.asIdeal)}.Finite :=
    (hB.ord.finite_ram.union ((finite_not_good P.prime.ne_zero).union
      (Ideal.finite_factors P.lev.2.1))).subset
      fun _ h => h.2.imp_right (Or.imp_right Ideal.dvd_iff_le.2)
  let B := hfin.toFinset
  have hmem : ∀ v, v ∈ B ↔ v ∉ Z.S ∧ (Z.Ram v ∨ ¬ Good q v ∨ P.lev.1 ≤ v.asIdeal) :=
    fun v => hfin.mem_toFinset
  have hgood : ∀ v, v ∉ Z.S → v ∉ B → ¬ Z.Ram v ∧ Good q v ∧ expo v P.lev.1 = 0 :=
    fun v hv h => by
      rw [hmem] at h
      push Not at h
      obtain ⟨h1, h2, h3⟩ := h hv
      exact ⟨h1, h2, (expo_eq_zero (Z := Z) P.lev.2.1 v).2 h3⟩
  refine ⟨⟨B, fun v h => ((hmem v).1 h).1, fun v h => (hmem v).2 ⟨fun hS => hB.red.1 v hS h,
    Or.inl h⟩, fun v hv h => (hgood v hv h).2, B.sup fun v => expo v P.lev.1,
    fun v h => Finset.le_sup (f := fun v => expo v P.lev.1) h, fun v h => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hgood v.1 v.2 h
  refine (hL q P.prime v.1 v.2 h1 h2 _ (P.lcov v) fun g hg => P.cover_σ (mem_Kl.2 fun w => ?_)).some
  by_cases hw : w = v
  · subst hw
    rw [X.comp_incl, Setup.InKl, h3]; exact hg
  · rw [X.comp_incl_ne v w hw]; exact inK_one _ _

namespace Dec

variable {P : PrimeQuot X q} (D : Dec P)

/-- `v` carries local data. -/
def Ok (v : Place Z.k) : Prop := v ∉ Z.S ∧ v ∉ D.B

/-- The local data at a good place. -/
def dat {v : Place Z.k} (h : D.Ok v) : LocData Z v (P.lcov ⟨v, h.1⟩) := D.L ⟨v, h.1⟩ h.2

/-- The local section at `v`. -/
def ls (v : Place Z.k) (g : Z.Gv v) : P.Ext := if h : D.Ok v then (D.dat h).sec g else 1

/-- The local cocycle at `v`. -/
def lc (v : Place Z.k) (g h : Z.Gv v) : ZMod q := if h' : D.Ok v then (D.dat h').coc g h else 0

/-- The local shift at `v`. -/
def lsh (v : Place Z.k) (α : Z.Dv v) (g : Z.Gv v) : ZMod q :=
  if h : D.Ok v then (D.dat h).shift α g else 0

/-- The local symbol at `v`. -/
def sym (v : Place Z.k) : Kv v → Kv v → ZMod q := if h : D.Ok v then (D.dat h).sym else 0

theorem ls_of {v : Place Z.k} (h : D.Ok v) (g : Z.Gv v) : D.ls v g = (D.dat h).sec g :=
  dite_eq_left h

theorem lc_of {v : Place Z.k} (h : D.Ok v) (g g' : Z.Gv v) : D.lc v g g' = (D.dat h).coc g g' :=
  dite_eq_left h

theorem lsh_of {v : Place Z.k} (h : D.Ok v) (α : Z.Dv v) (g : Z.Gv v) :
    D.lsh v α g = (D.dat h).shift α g := dite_eq_left h

theorem sym_of {v : Place Z.k} (h : D.Ok v) : D.sym v = (D.dat h).sym := dite_eq_left h

theorem proj_ls {v : Place Z.k} (h : D.Ok v) (g : Z.Gv v) :
    P.proj (D.ls v g) = X.incl ⟨v, h.1⟩ g := by
  rw [D.ls_of h]; exact (D.dat h).sec_over g

theorem ls_mem {v : Place Z.k} {g : Z.Gv v} (hg : Z.InK v 0 g) : D.ls v g ∈ P.σ := by
  by_cases h : D.Ok v
  · rw [D.ls_of h]; exact (D.dat h).sec_mem g hg
  · rw [ls, dite_eq_right h]; exact one_mem _

theorem ls_mul (v : Place Z.k) (g h : Z.Gv v) :
    D.ls v g * D.ls v h = P.emb (D.lc v g h) * D.ls v (g * h) := by
  by_cases h' : D.Ok v
  · rw [D.ls_of h', D.ls_of h', D.ls_of h', D.lc_of h']; exact (D.dat h').coc_eq g h
  · simp [ls, lc, h', P.emb_zero]

theorem lc_eq_zero {v : Place Z.k} {g h : Z.Gv v} (hg : Z.InK v 0 g) (hh : Z.InK v 0 h) :
    D.lc v g h = 0 := by
  have := mul_mem (D.ls_mem hg) (D.ls_mem hh)
  rw [D.ls_mul] at this
  exact Cv.eq_zero_of_mem_σ (C := P.cov) this
    (D.ls_mem (mem_Kloc.1 (mul_mem (mem_Kloc.2 hg) (mem_Kloc.2 hh))))

theorem not_ram {v : Place Z.k} (h : D.Ok v) : ¬ Z.Ram v := fun h' => h.2 (D.ram v h')

theorem commute_ls {v : Place Z.k} (g : Z.Gv v) {f : P.Ext}
    (hf : ∀ h : D.Ok v, X.comp ⟨v, h.1⟩ (P.proj f) = 1) : Commute (D.ls v g) f := by
  by_cases h : D.Ok v
  · exact P.commute_inc (D.not_ram h) (D.proj_ls h g) (hf h)
  · rw [ls, dite_eq_right h]; exact Commute.one_left _

theorem commute_ls_ls {v w : Place Z.k} (hvw : v ≠ w) (g : Z.Gv v) (g' : Z.Gv w) :
    Commute (D.ls v g) (D.ls w g') := D.commute_ls g fun h => by
  by_cases h' : D.Ok w
  · rw [D.proj_ls h']; exact X.comp_incl_ne _ _ (fun e => hvw (congrArg Subtype.val e)) _
  · rw [ls, dite_eq_right h', map_one, map_one]

/-! ## The product of the local sections -/

/-- The product of the local sections over `T`. -/
def pr (T : Finset (Place Z.k)) (a : X.A) : P.Ext :=
  T.noncommProd (fun v => D.ls v (cmp v a)) fun _ _ _ _ h => D.commute_ls_ls h _ _

theorem pr_insert {T : Finset (Place Z.k)} {v : Place Z.k} (hv : v ∉ T) (a : X.A) :
    D.pr (insert v T) a = D.ls v (cmp v a) * D.pr T a :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hv

theorem pr_empty (a : X.A) : D.pr ∅ a = 1 := rfl

theorem commute_pr {T : Finset (Place Z.k)} {v : Place Z.k} (hv : v ∉ T) (g : Z.Gv v)
    (a : X.A) : Commute (D.ls v g) (D.pr T a) :=
  Finset.noncommProd_commute _ _ _ _ fun w hw => D.commute_ls_ls (v := v) (w := w) (fun e => hv (e ▸ hw)) _ _

theorem comp_pr (T : Finset (Place Z.k)) (a : X.A) (w : Z.Out) :
    X.comp w (P.proj (D.pr T a)) = if w.1 ∈ T ∧ w.1 ∉ D.B then X.comp w a else 1 := by
  induction T using Finset.induction_on with
  | empty => simp [pr_empty]
  | insert v T hv ih =>
    rw [D.pr_insert hv, map_mul, map_mul, ih]
    by_cases h : D.Ok v
    · rw [D.proj_ls h]
      by_cases e : w.1 = v
      · obtain ⟨w, hw⟩ := w
        subst e
        rw [X.comp_incl, ite_eq_right fun h => hv h.1, mul_one,
          ite_eq_left ⟨Finset.mem_insert_self _ _, h.2⟩]
        exact cmp_out ⟨w, hw⟩ a
      · rw [X.comp_incl_ne _ _ fun e' => e (congrArg Subtype.val e'), one_mul]
        simp [e]
    · rw [ls, dite_eq_right h, map_one, map_one, one_mul]
      by_cases e : w.1 = v
      · subst e
        have : w.1 ∈ D.B := not_not.1 fun h' => h ⟨w.2, h'⟩
        simp [this]
      · simp [e]

theorem pr_mul (T : Finset (Place Z.k)) (a b : X.A) :
    D.pr T a * D.pr T b = P.emb (∑ v ∈ T, D.lc v (cmp v a) (cmp v b)) * D.pr T (a * b) := by
  induction T using Finset.induction_on with
  | empty => simp [pr_empty, P.emb_zero]
  | insert v T hv ih =>
    rw [D.pr_insert hv, D.pr_insert hv, D.pr_insert hv, Finset.sum_insert hv, mul_assoc,
      ← mul_assoc (D.pr T a), ← (D.commute_pr hv _ a).eq, mul_assoc, ih, P.mul_emb, P.mul_emb,
      ← mul_assoc (D.ls v _), D.ls_mul, mul_assoc, P.emb_ι, cmp_mul, add_comm]

/-- The part of `a` carried by the splitting over `K(lev)`. -/
def tl (T : Finset (Place Z.k)) (a : X.A) : X.A := partA {w | w.1 ∈ D.B ∨ w.1 ∉ T} a

theorem tl_mul (T : Finset (Place Z.k)) (a b : X.A) : D.tl T (a * b) = D.tl T a * D.tl T b :=
  X.ext _ _ fun w => by
    simp only [tl, map_mul, comp_partA]; split_ifs <;> simp

/-- `a` is deep on `B` and integral outside `B ∪ T`. -/
def Adm (T : Finset (Place Z.k)) (a : X.A) : Prop :=
  ∀ w : Z.Out, (w.1 ∈ D.B → Z.InK w.1 D.m (X.comp w a)) ∧
    (w.1 ∉ D.B → w.1 ∉ T → Z.InK w.1 0 (X.comp w a))

variable {D}

theorem Adm.mono {T T' : Finset (Place Z.k)} {a : X.A} (h : D.Adm T a) (hT : T ⊆ T') :
    D.Adm T' a := fun w => ⟨(h w).1, fun h1 h2 => (h w).2 h1 fun h3 => h2 (hT h3)⟩

theorem Adm.tl_mem {T : Finset (Place Z.k)} {a : X.A} (h : D.Adm T a) :
    D.tl T a ∈ Kl X P.lev := mem_Kl.2 fun w => by
  rw [tl, comp_partA]
  split_ifs with hw
  · by_cases hB : w.1 ∈ D.B
    · exact inK_mono (D.hm _ hB) ((h w).1 hB)
    · rw [Setup.InKl, (D.good _ w.2 hB).2]; exact (h w).2 hB (hw.resolve_left hB)
  · exact inK_one _ _

variable (D)

/-- The section attached to `T`. -/
def secT (T : Finset (Place Z.k)) (a : X.A) : P.Ext := D.pr T a * P.sl (D.tl T a)

variable {D}

theorem proj_secT {T : Finset (Place Z.k)} {a : X.A} (h : D.Adm T a) :
    P.proj (D.secT T a) = a := X.ext _ _ fun w => by
  rw [secT, map_mul, map_mul, D.comp_pr, (P.sl_spec h.tl_mem).2, tl, comp_partA]
  by_cases h1 : w.1 ∈ D.B <;> by_cases h2 : w.1 ∈ T <;> simp [h1, h2]

theorem secT_mul {T : Finset (Place Z.k)} {a b : X.A} (ha : D.Adm T a) (hb : D.Adm T b) :
    D.secT T a * D.secT T b =
      P.emb (∑ v ∈ T, D.lc v (cmp v a) (cmp v b)) * D.secT T (a * b) := by
  have hc : Commute (D.pr T b) (P.sl (D.tl T a)) :=
    (Finset.noncommProd_commute _ _ _ _ fun v hv => (D.commute_ls _ fun h => by
      rw [(P.sl_spec ha.tl_mem).2]
      exact comp_partA_of_notMem _ fun h' => h'.elim h.2 fun h'' => h'' hv).symm).symm
  rw [secT, secT, secT, mul_assoc, ← mul_assoc (P.sl _), ← hc.eq, mul_assoc, ← mul_assoc,
    D.pr_mul, mul_assoc, P.sl_mul ha.tl_mem hb.tl_mem, D.tl_mul]

theorem secT_insert {T : Finset (Place Z.k)} {v : Place Z.k} {a : X.A} (h : D.Adm T a) :
    D.secT (insert v T) a = D.secT T a := by
  by_cases hv : v ∈ T
  · rw [Finset.insert_eq_of_mem hv]
  have h' : D.Adm (insert v T) a := h.mono (Finset.subset_insert _ _)
  have hmem : D.ls v (cmp v a) ∈ P.σ := by
    by_cases hv' : D.Ok v
    · exact D.ls_mem (by rw [cmp_out ⟨v, hv'.1⟩]; exact (h ⟨v, hv'.1⟩).2 hv'.2 hv)
    · rw [ls, dite_eq_right hv']; exact one_mem _
  have e : D.secT (insert v T) a = D.pr T a * (D.ls v (cmp v a) * P.sl (D.tl (insert v T) a)) := by
    rw [secT, D.pr_insert hv, (D.commute_pr hv _ a).eq, mul_assoc]
  have := (proj_secT h').trans (proj_secT h).symm
  rw [e, map_mul P.proj (D.pr T a), secT, map_mul P.proj (D.pr T a)] at this
  rw [e, secT, P.eq_σ (mul_left_cancel this) (mul_mem hmem (P.sl_spec h'.tl_mem).1)
    (P.sl_spec h.tl_mem).1]

theorem secT_union {T U : Finset (Place Z.k)} {a : X.A} (h : D.Adm T a) :
    D.secT (T ∪ U) a = D.secT T a := by
  induction U using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert v U _ ih =>
    rw [Finset.union_insert, secT_insert (h.mono Finset.subset_union_left), ih]

theorem secT_congr {T T' : Finset (Place Z.k)} {a : X.A} (h : D.Adm T a) (h' : D.Adm T' a) :
    D.secT T a = D.secT T' a := by
  rw [← secT_union (U := T') h, Finset.union_comm, secT_union h']

/-- The places where `g` is not integral. -/
def supp (g : Z.G) : Finset (Place Z.k) := (finite_not_inK g).toFinset

theorem inK_of_notMem_supp {g : Z.G} {v : Place Z.k} (h : v ∉ supp g) :
    Z.InK v 0 (Z.toLoc v g) := not_not.1 fun h' => h ((finite_not_inK g).mem_toFinset.2 h')

theorem adm_of {T : Finset (Place Z.k)} {g : Z.G} (hg : DeepOn Z D.B D.m g)
    (hT : ∀ v, D.Ok v → v ∉ T → Z.InK v 0 (Z.toLoc v g)) : D.Adm T (X.θ (X.ι g)) := fun w => by
  rw [X.θ_ι]; exact ⟨hg _, fun h1 h2 => hT _ ⟨w.2, h1⟩ h2⟩

variable (D)

/-- The difference between the global splitting and the product of the local sections. -/
def δ (g : Z.G) : ZMod q := Cv.df P.cov (P.π (X.ι g)) (D.secT (supp g) (X.θ (X.ι g)))

variable {D}

theorem δ_spec {T : Finset (Place Z.k)} {g : Z.G} (h : D.Adm T (X.θ (X.ι g))) :
    P.π (X.ι g) = P.emb (D.δ g) * D.secT T (X.θ (X.ι g)) := by
  have h' : D.Adm (supp g) (X.θ (X.ι g)) := adm_of (fun v hv => by
    have := (h ⟨v, D.out v hv⟩).1 hv; rwa [X.θ_ι] at this) fun _ _ => inK_of_notMem_supp
  rw [secT_congr h h']
  exact Cv.df_spec (C := P.cov) (proj_secT h').symm

theorem δ_eq {T : Finset (Place Z.k)} {g : Z.G} {c : ZMod q} (h : D.Adm T (X.θ (X.ι g)))
    (hc : P.π (X.ι g) = P.emb c * D.secT T (X.θ (X.ι g))) : D.δ g = c :=
  P.emb_inj (mul_right_cancel ((δ_spec h).symm.trans hc))

/-- The local cocycle on global elements. -/
def coc (D : Dec P) (v : Place Z.k) (g h : Z.G) : ZMod q := D.lc v (Z.toLoc v g) (Z.toLoc v h)

theorem coc_eq_zero {v : Place Z.k} {g h : Z.G} (hg : Z.InK v 0 (Z.toLoc v g))
    (hh : Z.InK v 0 (Z.toLoc v h)) : D.coc v g h = 0 := D.lc_eq_zero hg hh

theorem coc_of_not {v : Place Z.k} (hv : ¬ D.Ok v) (g h : Z.G) : D.coc v g h = 0 :=
  dite_eq_right hv

theorem deepOn_mul {V : Finset (Place Z.k)} {n : ℕ} {g h : Z.G} (hg : DeepOn Z V n g)
    (hh : DeepOn Z V n h) : DeepOn Z V n (g * h) := fun v hv =>
  mem_Kloc.1 (by rw [map_mul]; exact mul_mem (mem_Kloc.2 (hg v hv)) (mem_Kloc.2 (hh v hv)))

/-- **Decomposition of the global cocycle.** -/
theorem δ_mul {T : Finset (Place Z.k)} {g h : Z.G} (hg : DeepOn Z D.B D.m g)
    (hh : DeepOn Z D.B D.m h)
    (hT : ∀ v, D.Ok v → v ∉ T → Z.InK v 0 (Z.toLoc v g) ∧ Z.InK v 0 (Z.toLoc v h)) :
    D.δ (g * h) = D.δ g + D.δ h + ∑ v ∈ T, D.coc v g h := by
  have ha := adm_of hg fun v hv hT' => (hT v hv hT').1
  have hb := adm_of hh fun v hv hT' => (hT v hv hT').2
  refine δ_eq (T := T) (adm_of (deepOn_mul hg hh) fun v hv hT' => mem_Kloc.1 (by
      rw [map_mul]
      exact mul_mem (mem_Kloc.2 (hT v hv hT').1) (mem_Kloc.2 (hT v hv hT').2))) ?_
  have hs : ∑ v ∈ T, D.lc v (cmp v (X.θ (X.ι g))) (cmp v (X.θ (X.ι h))) =
      ∑ v ∈ T, D.coc v g h := Finset.sum_congr rfl fun v _ => by
    by_cases hv : v ∈ Z.S
    · have : ¬ D.Ok v := fun h => h.1 hv
      rw [coc_of_not this, lc, dite_eq_right this]
    · rw [cmp_ι hv, cmp_ι hv]; rfl
  rw [← hs, map_mul, map_mul, δ_spec ha, δ_spec hb, mul_assoc, P.mul_emb, P.emb_ι,
    secT_mul ha hb, P.emb_ι, ← map_mul, ← map_mul]

/-- If every local cocycle vanishes, the extension is absurd. -/
theorem false_of_coc (hS : SemiAb Z) (h0 : ∀ v g h, D.coc v g h = 0) : False := by
  obtain ⟨n, hn⟩ := hS D.B D.ram D.m q P.prime D.δ fun g h hg hh => by
    rw [δ_mul (T := supp g ∪ supp h) hg hh fun v _ hv =>
      ⟨inK_of_notMem_supp fun h' => hv (Finset.mem_union_left _ h'),
        inK_of_notMem_supp fun h' => hv (Finset.mem_union_right _ h')⟩]
    simp [h0]
  obtain ⟨l, hl⟩ := exists_lev (Z := Z) (D.B.subtype (· ∉ Z.S)) fun _ => max D.m n
  refine P.false_of_mem_σ l fun g hg => ?_
  have hd : DeepOn Z D.B (max D.m n) g := fun v hv => by
    have := mem_Kl.1 hg ⟨v, D.out v hv⟩
    rw [X.θ_ι] at this
    exact inK_mono (hl _ (Finset.mem_subtype.2 hv)) this
  have ha : D.Adm ∅ (X.θ (X.ι g)) := adm_of (fun v hv => inK_mono (le_max_left _ _) (hd v hv))
    fun v hv _ => by
      have := mem_Kl.1 hg ⟨v, hv.1⟩
      rw [X.θ_ι] at this
      exact inK_mono (Nat.zero_le _) this
  rw [δ_spec ha, hn g fun v hv => inK_mono (le_max_right _ _) (hd v hv), P.emb_zero, one_mul,
    secT, pr_empty, one_mul]
  exact (P.sl_spec ha.tl_mem).1

end Dec

end

end Metaplectic
