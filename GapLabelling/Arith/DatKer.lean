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

public import GapLabelling.Arith.DatSurf

@[expose] public section

section
noncomputable section

namespace GapLabelling.Arith.Dat

open GapLabelling.Shared GapLabelling.Oper Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open scoped InnerProductSpace

/-! ### General facts on kernels -/

section Gen
variable {o : Off} {τ : Type} [Fintype τ]

lemma isReal_mul {A B : Ker o τ Fib} (hA : A.IsReal) (hB : B.IsReal) : (A * B).IsReal :=
  fun p a b => by
    rw [Ker.mul_k, AntiInv.op_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [AntiInv.op_mul, hA, hB]

lemma re_zero : IsRe 0 := AntiInv.op_zero _
lemma re_one : IsRe 1 := AntiInv.op_one _
lemma re_sum {ι : Type} (s : Finset ι) {T : ι → FOp} (h : ∀ i, IsRe (T i)) :
    IsRe (∑ i ∈ s, T i) := by
  unfold IsRe; rw [AntiInv.op_sum]; exact Finset.sum_congr rfl fun i _ => h i
lemma re_zs (z : ℤ) {T : FOp} (h : IsRe T) : IsRe (zs z T) := by
  unfold IsRe zs; rw [AntiInv.op_smul, h, map_intCast]
lemma re_ite {P : Prop} [Decidable P] {T : FOp} (h : IsRe T) : IsRe (if P then T else 0) := by
  split_ifs
  exacts [h, re_zero]

lemma re_cw {M : Sq} (hM : M.Valid) (T : Tab) (i j : Fin 4) (s r : Fin 3) :
    IsRe (cw M T i j s r) := by
  refine re_zs _ ?_
  rcases T.wt s r with _ | X
  · exact re_one
  · exact re_sum _ fun a => re_ite (hM.real.2.2.2 a)

lemma re_dg (L : Lay) {T : FOp} (h : IsRe T) (i j : Fin 4) (s r : Fin 3) :
    IsRe (CW.dg L T i j s r) := re_ite h

lemma star_zero_k : star (0 : Ker o τ Fib) = 0 := Ker.ext fun _ _ _ => star_zero _
lemma star_neg_k (A : Ker o τ Fib) : star (-A) = -star A := Ker.ext fun _ _ _ => star_neg _

lemma mul_assoc_k (A B C : Ker o τ Fib) : A * B * C = A * (B * C) := Ker.ext_act fun _ _ => by simp

lemma maps_star {A B C : Ker o τ Fib} (h : Maps A B C) : Maps (star B) (star A) (star C) :=
  ⟨by rw [← Ker.star_mul', h.2], by rw [← Ker.star_mul', h.1]⟩

lemma inner_mul_star [DecidableEq τ] (A B : Ker o τ Fib) (p : Pl) (a c : τ × Lam) (u v : Fib) :
    ⟪u, (star A * B).k p a c v⟫_ℂ = ∑ b ∈ A.nb' a, ⟪A.k p b a u, B.k p b c v⟫_ℂ := by
  have e : (star A * B).k p a c = ∑ b ∈ A.nb' a, star (A.k p b a) * B.k p b c := by
    rw [Ker.mul_k]
    refine (Finset.sum_subset (s₂ := (star A).nb a ∪ A.nb' a) Finset.subset_union_left
      fun b _ hb => by rw [(star A).eq_zero_of_notMem hb, zero_mul]).trans ?_
    refine (Finset.sum_subset Finset.subset_union_right fun b _ hb => ?_).symm
    have : A.k p b a = 0 := by_contra fun h => hb (A.mem_nb' h)
    simp [this]
  rw [e, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun b _ => inner_star_right (A.k p b a) u (B.k p b c v)

end Gen

/-! ### Sites -/

/-- Type of a site: dart type, square, slot. -/
abbrev Ty (n : ℕ) := Fin n × (Fin 4 × Fin 4) × Fin 3

abbrev Site (n : ℕ) := Ty n × Lam

def sdt {n : ℕ} (a : Site n) : Dart n := (a.1.1, a.2)
def scl {n : ℕ} (a : Site n) : Cell (Dart n) := (sdt a, a.1.2.1)
def ssl {n : ℕ} (a : Site n) : Fin 3 := a.1.2.2
def site {n : ℕ} (c : Cell (Dart n)) (s : Fin 3) : Site n := ((c.1.1, c.2, s), c.1.2)

@[simp] lemma scl_site {n : ℕ} (c : Cell (Dart n)) (s : Fin 3) : scl (site c s) = c := rfl
@[simp] lemma ssl_site {n : ℕ} (c : Cell (Dart n)) (s : Fin 3) : ssl (site c s) = s := rfl
@[simp] lemma site_eta {n : ℕ} (a : Site n) : site (scl a) (ssl a) = a := rfl
lemma site_inj {n : ℕ} {c c' : Cell (Dart n)} {s s' : Fin 3} :
    site c s = site c' s' ↔ c = c' ∧ s = s' :=
  ⟨fun h => ⟨congrArg scl h, congrArg ssl h⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩

lemma scl_sh {n : ℕ} (h : Lam) (a : Site n) : scl (sh h a) = cmap (Dart.shift h) (scl a) := rfl

/-! ### Kernels from entries -/

section Mk
variable {o : Off} (S : Surf o)

/-- Entries indexed by squares and slots. -/
abbrev Ent := Pl → Cell (Dart S.n) → Fin 3 → Cell (Dart S.n) → Fin 3 → FOp

open Classical in
/-- Restrict entries to present darts. -/
def gate (E : Ent S) : Ent S := fun p c s y r => if On S p c.1 ∧ On S p y.1 then E p c s y r else 0

lemma gate_on {E : Ent S} {p : Pl} {c y : Cell (Dart S.n)} (s r : Fin 3) (hc : On S p c.1)
    (hy : On S p y.1) : gate S E p c s y r = E p c s y r := if_pos ⟨hc, hy⟩

lemma on_of_gate {E : Ent S} {p : Pl} {c y : Cell (Dart S.n)} {s r : Fin 3}
    (h : gate S E p c s y r ≠ 0) : On S p c.1 ∧ On S p y.1 := by
  by_contra hn; exact h (if_neg hn)

lemma gate_ne {E : Ent S} {p : Pl} {c y : Cell (Dart S.n)} {s r : Fin 3}
    (h : gate S E p c s y r ≠ 0) : E p c s y r ≠ 0 := by
  rwa [gate_on S s r (on_of_gate S h).1 (on_of_gate S h).2] at h

/-- Conditions on entries. -/
structure EntOk (E : Ent S) (W : Pl → Cell (Dart S.n) → Finset (Cell (Dart S.n))) : Prop where
  equi : ∀ p c s y r h, On S p c.1 → E (p + proj h) (cmap (Dart.shift h) c) s
    (cmap (Dart.shift h) y) r = E p c s y r
  win : ∀ p c s y r, On S p c.1 → E p c s y r ≠ 0 → y ∈ W p c
  wlcl : ∀ c, Lcl o fun p => W p c
  lcl : ∀ c s y r, Lcl o fun p => gate S E p c s y r

lemma gate_equi {E : Ent S} {W} (hE : EntOk S E W) (p : Pl) (c : Cell (Dart S.n)) (s : Fin 3)
    (y : Cell (Dart S.n)) (r : Fin 3) (h : Lam) :
    gate S E (p + proj h) (cmap (Dart.shift h) c) s (cmap (Dart.shift h) y) r = gate S E p c s y r := by
  by_cases hc : On S p c.1 ∧ On S p y.1
  · rw [gate_on S s r hc.1 hc.2, gate_on S (c := cmap _ c) (y := cmap _ y) s r
      ((on_sh S p h _).2 hc.1) ((on_sh S p h _).2 hc.2), hE.equi p c s y r h hc.1]
  · have hc' : ¬ (On S (p + proj h) (cmap (Dart.shift h) c).1 ∧
        On S (p + proj h) (cmap (Dart.shift h) y).1) := by
      simpa [cmap, on_sh] using hc
    unfold gate; rw [if_neg hc, if_neg hc']

lemma exists_offs {W : Pl → Cell (Dart S.n) → Finset (Cell (Dart S.n))}
    (hW : ∀ c, Lcl o fun p => W p c) :
    ∃ T : Finset Lam, ∀ p (t : Fin S.n) ij y, y ∈ W p ((t, 0), ij) → y.1.2 ∈ T := by
  have h : ∀ (t : Fin S.n) (ij : Fin 4 × Fin 4), ∃ T : Finset Lam, ∀ p y,
      y ∈ W p ((t, 0), ij) → y.1.2 ∈ T := fun t ij => by
    have h := (hW ((t, 0), ij)).finite_range
    exact ⟨h.toFinset.biUnion fun B => B.image fun y => y.1.2, fun p y hy =>
      Finset.mem_biUnion.2 ⟨_, h.mem_toFinset.2 ⟨p, rfl⟩, Finset.mem_image_of_mem _ hy⟩⟩
  choose T hT using h
  exact ⟨Finset.univ.biUnion fun t => Finset.univ.biUnion (T t), fun p t ij y hy =>
    Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_biUnion.2
      ⟨ij, Finset.mem_univ _, hT t ij p y hy⟩⟩⟩

def mkKer (E : Ent S) (W : Pl → Cell (Dart S.n) → Finset (Cell (Dart S.n))) (hE : EntOk S E W) :
    Ker o (Ty S.n) Fib where
  k p a b := gate S E p (scl a) (ssl a) (scl b) (ssl b)
  equi p a b h := gate_equi S hE p (scl a) (ssl a) (scl b) (ssl b) h
  prop := ⟨(exists_offs S hE.wlcl).choose, fun p a b h => by
    have e := gate_equi S hE (p - proj a.2) ((a.1.1, 0), a.1.2.1) (ssl a)
      ((b.1.1, b.2 - a.2), b.1.2.1) (ssl b) a.2
    simp only [sub_add_cancel, cmap, Dart.shift, zero_add] at e
    rw [show gate S E p (scl a) (ssl a) (scl b) (ssl b) = _ from e] at h
    exact (exists_offs S hE.wlcl).choose_spec _ _ _ _ (hE.win _ _ _ _ _ (on_of_gate S h).1
      (gate_ne S h))⟩
  lcl a b := hE.lcl _ _ _ _
  bnd t := (bnd_on S t.1).mono fun p ⟨b, hb⟩ => (on_of_gate S hb).1

end Mk




/-! ### Kernels with semantics -/

section OpSec
variable {o : Off} (S : Surf o)

/-- The site of a present square and slot. -/
def emb {p : Pl} (c : Cell (Dt S p)) (s : Fin 3) : Site S.n := site (cmap Subtype.val c) s

lemma emb_inj {p : Pl} {c c' : Cell (Dt S p)} {s s' : Fin 3} :
    emb S c s = emb S c' s' ↔ c = c' ∧ s = s' := by
  rw [emb, emb, site_inj, (cmap_inj Subtype.val_injective).eq_iff]

lemma emb_on {p : Pl} (c : Cell (Dt S p)) (s : Fin 3) : On S p (sdt (emb S c s)) := c.1.2

lemma exists_emb {p : Pl} {a : Site S.n} (h : On S p (sdt a)) :
    ∃ c s, emb S (p := p) c s = a := ⟨(⟨sdt a, h⟩, a.1.2.1), ssl a, rfl⟩

/-- Read a family on the present sites. -/
def rd (p : Pl) (x : Site S.n → Fib) : St (Dt S p) := fun c s => x (emb S c s)

/-- A kernel on present sites with its semantics. -/
structure Op where
  ker : Ker o (Ty S.n) Fib
  sem : ∀ p, St (Dt S p) → St (Dt S p)
  agree : ∀ p x, rd S p (ker.act p x) = sem p (rd S p x)
  supp : ∀ p a b, ker.k p a b ≠ 0 → On S p (sdt a) ∧ On S p (sdt b)

variable {S}

namespace Op

lemma k_emb (A : Op S) {p : Pl} (c : Cell (Dt S p)) (s : Fin 3) (y : Cell (Dt S p)) (r : Fin 3)
    (v : Fib) : A.ker.k p (emb S c s) (emb S y r) v =
      A.sem p (rd S p (Pi.single (emb S y r) v)) c s := by
  rw [← A.agree, ← Ker.act_single]; rfl

lemma ext {A B : Op S} (h : ∀ p f, A.sem p f = B.sem p f) : A.ker = B.ker := by
  refine Ker.ext fun p a b => ?_
  by_cases hab : On S p (sdt a) ∧ On S p (sdt b)
  · obtain ⟨c, s, rfl⟩ := exists_emb S hab.1
    obtain ⟨y, r, rfl⟩ := exists_emb S hab.2
    ext1 v
    rw [k_emb, k_emb, h]
  · rw [not_not.1 fun e => hab (A.supp p a b e), not_not.1 fun e => hab (B.supp p a b e)]

def mul (A B : Op S) : Op S where
  ker := A.ker * B.ker
  sem p f := A.sem p (B.sem p f)
  agree p x := by rw [Ker.act_mul, A.agree, B.agree]
  supp p a c h := by
    rw [Ker.mul_k] at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨(A.supp _ _ _ (left_ne_zero_of_mul hb)).1, (B.supp _ _ _ (right_ne_zero_of_mul hb)).2⟩

def add (A B : Op S) : Op S where
  ker := A.ker + B.ker
  sem p f := A.sem p f + B.sem p f
  agree p x := by rw [Ker.act_add', ← A.agree, ← B.agree]; rfl
  supp p a b h := by
    by_cases e : A.ker.k p a b = 0
    · exact B.supp p a b fun e' => h (by rw [Ker.add_k, e, e', add_zero])
    · exact A.supp p a b e

def zero : Op S where
  ker := 0
  sem _ _ := 0
  agree p x := by rw [Ker.act_zero']; rfl
  supp _ _ _ h := absurd rfl h

def neg (A : Op S) : Op S where
  ker := -A.ker
  sem p f := -A.sem p f
  agree p x := by rw [Ker.act_neg, ← A.agree]; rfl
  supp p a b h := A.supp p a b fun e => h (by rw [Ker.neg_k, e, neg_zero])

instance : Mul (Op S) := ⟨mul⟩
instance : Add (Op S) := ⟨add⟩
instance : Zero (Op S) := ⟨zero⟩
instance : Neg (Op S) := ⟨neg⟩

@[simp] lemma mul_ker (A B : Op S) : (A * B).ker = A.ker * B.ker := rfl
@[simp] lemma add_ker (A B : Op S) : (A + B).ker = A.ker + B.ker := rfl
@[simp] lemma zero_ker : (0 : Op S).ker = 0 := rfl
@[simp] lemma neg_ker (A : Op S) : (-A).ker = -A.ker := rfl
@[simp] lemma mul_sem (A B : Op S) (p f) : (A * B).sem p f = A.sem p (B.sem p f) := rfl
@[simp] lemma add_sem (A B : Op S) (p f) : (A + B).sem p f = A.sem p f + B.sem p f := rfl
@[simp] lemma zero_sem (p f) : (0 : Op S).sem p f = 0 := rfl
@[simp] lemma neg_sem (A : Op S) (p f) : (-A).sem p f = -A.sem p f := rfl

/-- Replace the semantics by an equal one. -/
def cast (A : Op S) (sem : ∀ p, St (Dt S p) → St (Dt S p)) (h : ∀ p f, A.sem p f = sem p f) :
    Op S := ⟨A.ker, sem, fun p x => (A.agree p x).trans (h p _), A.supp⟩

@[simp] lemma cast_ker (A : Op S) sem h : (A.cast sem h).ker = A.ker := rfl
@[simp] lemma cast_sem (A : Op S) sem h : (A.cast sem h).sem = sem := rfl

lemma eq {A B : Op S} (h : ∀ p f, A.sem p f = B.sem p f) : A.ker = B.ker := ext h

end Op

/-- Build an operator from entries. -/
def mkOp (E : Ent S) (W : Pl → Cell (Dart S.n) → Finset (Cell (Dart S.n))) (hE : EntOk S E W)
    (sem : ∀ p, St (Dt S p) → St (Dt S p))
    (h : ∀ p x c s, (mkKer S E W hE).act p x (emb S c s) = sem p (rd S p x) c s) : Op S :=
  ⟨mkKer S E W hE, sem, fun p x => funext fun c => funext fun s => h p x c s,
    fun _ _ _ e => on_of_gate S e⟩

lemma mkKer_k (E : Ent S) W (hE : EntOk S E W) (p : Pl) (c : Cell (Dt S p)) (s : Fin 3)
    (y : Cell (Dt S p)) (r : Fin 3) :
    (mkKer S E W hE).k p (emb S c s) (emb S y r) =
      E p (cmap Subtype.val c) s (cmap Subtype.val y) r := gate_on S s r c.1.2 y.1.2

/-- Action of a built kernel over a finite set of present sites. -/
lemma mkKer_act (E : Ent S) W (hE : EntOk S E W) (p : Pl) (x : Site S.n → Fib)
    (c : Cell (Dt S p)) (s : Fin 3) (T : Finset (Cell (Dt S p) × Fin 3))
    (hT : ∀ y r, E p (cmap Subtype.val c) s (cmap Subtype.val y) r ≠ 0 → (y, r) ∈ T) :
    (mkKer S E W hE).act p x (emb S c s) =
      ∑ z ∈ T, E p (cmap Subtype.val c) s (cmap Subtype.val z.1) z.2 (x (emb S z.1 z.2)) := by
  rw [Ker.act_eq_sum _ p x _ (T.image fun z => emb S z.1 z.2) fun b hb => ?_,
    Finset.sum_image fun z _ z' _ e => Prod.ext ((emb_inj S).1 e).1 ((emb_inj S).1 e).2]
  · exact Finset.sum_congr rfl fun z _ => by rw [mkKer_k]
  · obtain ⟨y, r, rfl⟩ := exists_emb S (on_of_gate S hb).2
    rw [mkKer_k] at hb
    exact Finset.mem_image.2 ⟨(y, r), hT y r hb, rfl⟩

/-! #### Cellwise operators -/

def cwE (C : CW) : Ent S := fun _ c s y r => if c = y then C c.2.1 c.2.2 s r else 0

lemma lcl_gate {E : Ent S} (c : Cell (Dart S.n)) (s : Fin 3) (y : Cell (Dart S.n)) (r : Fin 3)
    (h : Lcl o fun p => E p c s y r) : Lcl o fun p => gate S E p c s y r := by
  classical
  exact (((lcl_on S c.1).map₂ (lcl_on S y.1) And).map₂ h fun P T => if P then T else 0).congr
    fun p => by unfold gate; congr

lemma cwE_ok (C : CW) : EntOk S (cwE C) fun _ c => {c} where
  equi p c s y r h _ := by
    simp only [cwE, (cmap_inj (shift_inj h)).eq_iff]; rfl
  win p c s y r _ h := by
    unfold cwE at h; split_ifs at h with e
    · simp [e]
    · exact absurd rfl h
  wlcl c := Lcl.const _
  lcl c s y r := lcl_gate c s y r (Lcl.const _)

def cwOp (C : CW) : Op S := mkOp (cwE C) _ (cwE_ok C) (fun _ => C.ap) fun p x c s => by
  rw [mkKer_act _ _ _ p x c s ({c} ×ˢ Finset.univ) fun y r h => by
    unfold cwE at h; split_ifs at h with e
    · simp [(cmap_inj Subtype.val_injective e)]
    · exact absurd rfl h, Finset.sum_product, Finset.sum_singleton]
  simp only [cwE, if_true]; rfl

@[simp] lemma cwOp_sem (C : CW) (p : Pl) : (cwOp (S := S) C).sem p = C.ap := rfl

lemma cwOp_k (C : CW) (p : Pl) (a b : Site S.n) : (cwOp (S := S) C).ker.k p a b =
    gate S (cwE C) p (scl a) (ssl a) (scl b) (ssl b) := rfl

lemma cwOp_real {C : CW} (h : ∀ i j s r, IsRe (C i j s r)) : (cwOp (S := S) C).ker.IsReal := by
  intro p a b
  rw [cwOp_k]; unfold gate cwE
  classical
  exact re_ite (re_ite (h _ _ _ _))

abbrev up' {p : Pl} (c : Cell (Dt S p)) : Cell (Dart S.n) := cmap Subtype.val c

lemma gate_off {E : Ent S} {p : Pl} {c y : Cell (Dart S.n)} (s r : Fin 3)
    (h : ¬ (On S p c.1 ∧ On S p y.1)) : gate S E p c s y r = 0 := if_neg h

lemma star_gate {E E' : Ent S} (p : Pl) (a b : Site S.n)
    (h : ∀ (c : Cell (Dt S p)) s (y : Cell (Dt S p)) r, star (E p (up' y) r (up' c) s) =
      E' p (up' c) s (up' y) r) :
    star (gate S E p (scl b) (ssl b) (scl a) (ssl a)) =
      gate S E' p (scl a) (ssl a) (scl b) (ssl b) := by
  by_cases hab : On S p (sdt a) ∧ On S p (sdt b)
  · obtain ⟨c, s, rfl⟩ := exists_emb S hab.1
    obtain ⟨y, r, rfl⟩ := exists_emb S hab.2
    simp only [emb, scl_site, ssl_site]
    rw [gate_on S (c := up' y) (y := up' c) r s y.1.2 c.1.2,
      gate_on S (c := up' c) (y := up' y) s r c.1.2 y.1.2, h]
  · rw [gate_off (E := E') _ _ hab, gate_off (E := E) (c := scl b) (y := scl a) _ _
      fun e => hab e.symm]; exact star_zero FOp

lemma cwOp_star (C : CW) : star (cwOp (S := S) C).ker = (cwOp (S := S) C.adj).ker := by
  refine Ker.ext fun p a b => star_gate (E := cwE C) (E' := cwE C.adj) p a b fun c s y r => ?_
  unfold cwE
  by_cases e : c = y
  · subst e; simp only [if_true]; rfl
  · simp only [(cmap_inj (Subtype.val_injective (p := On S p))).eq_iff, e, Ne.symm e, if_false]
    exact star_zero FOp

lemma adj_dg (L : Lay) (T : FOp) : (CW.dg L T).adj = CW.dg L (star T) := by
  funext i j s r
  conv_rhs => rw [← CW.tp_dg]
  simp only [CW.adj, CW.tp, CW.dg]
  split_ifs
  exacts [rfl, star_zero FOp]

lemma adj_up (M : Sq) (n : Fin 3) : (UA M n).adj = DB M n := by
  funext i j s r
  rw [DB, cw_tp, CW.adj, CW.tp, UA, cw_up, star_zs, star_one]

end OpSec

end GapLabelling.Arith.Dat
end
end
