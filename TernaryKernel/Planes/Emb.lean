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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Planes.Gen
public import TernaryKernel.Planes.Plane

/-!
# The quaternion group of a rational plane through `e₀`

For a rational vector `(0, a, b)` of norm `n > 0`, `eHom` and `eLoc` embed `SL₁(-δ, -n)` into
`G` as the group of the plane `⟨e₀, (0, a, b)⟩`. `eApprox` is strong approximation there.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib TernaryKernel NumberField
open Full (Quat SL1 nrd qmap Aniso expo)
open scoped Matrix

noncomputable section

/-! ## The embedding over any field -/

section Field

variable {F : Type} [Field F] [CharZero F] {δ b₁ b₂ : ℕ} {α β : F}

/-- `SL₁(-δ, -n) → SU₃` in the plane `⟨e₀, (0, a, b)⟩`. -/
def embHom {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (ha : α = -δ)
    (hb : β = -(1 * nP b₁ b₂ a b)) : SL1 α β →* SUq F δ b₁ b₂ where
  toFun u := embG h _ (good2_bq ha hb u)
  map_one' := mat_inj (by
    change emb b₁ b₂ a b (bq 1 _ _) = 1
    rw [Full.SL1.val_one, bq_one, emb_one h])
  map_mul' u w := mat_inj (by
    change emb b₁ b₂ a b (bq 1 _ _) = emb b₁ b₂ a b (bq 1 _ _) * emb b₁ b₂ a b (bq 1 _ _)
    rw [Full.SL1.val_mul, bq_mul ha hb, emb_mul h])

theorem mat_embHom {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (ha : α = -δ)
    (hb : β = -(1 * nP b₁ b₂ a b)) (u : SL1 α β) :
    mat (embHom h ha hb u) = emb b₁ b₂ a b (bq 1 (nP b₁ b₂ a b) u.val) := rfl

theorem hasE_of {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (ha : α = -δ)
    (hb : β = -(1 * nP b₁ b₂ a b)) {S : Subgroup (SUq F δ b₁ b₂)}
    (hS : ∀ u, embHom h ha hb u ∈ S) : HasE S a b := by
  refine ⟨h, ?_⟩
  rintro g ⟨A, hA, e⟩
  obtain ⟨u, rfl⟩ := exists_bq ha hb one_ne_zero hA
  rw [mat_inj (e.trans (mat_embHom h ha hb u).symm)]
  exact hS u

theorem map_nP {E : Type} [Field E] (f : F →+* E) (a b : QA F δ) :
    nP b₁ b₂ (mapQ f a) (mapQ f b) = f (nP b₁ b₂ a b) := by simp [nP, nq]

theorem map_emb {E : Type} [Field E] (f : F →+* E) (a b : QA F δ) (u : Quat α β) :
    (emb b₁ b₂ a b (bq 1 (nP b₁ b₂ a b) u)).map (mapQ f) =
      emb b₁ b₂ (mapQ f a) (mapQ f b) (bq 1 (nP b₁ b₂ (mapQ f a) (mapQ f b)) (qmap f u)) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [emb, embM, bq, nP, nq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Left factor of `embM - 1`. -/
def eL (a b : QA F δ) : M3 (QA F δ) := !![1, 0, 0; 0, a, 0; 0, b, 0]

/-- Right factor of `embM - 1`. -/
def eR (b₁ b₂ : ℕ) (m a b : QA F δ) : M3 (QA F δ) :=
  !![1, 0, 0; 0, m * (b₁ * cjQ a), m * (b₂ * cjQ b); 0, 0, 0]

theorem embM_sub_one (m a b : QA F δ) (A : B2 (QA F δ)) :
    embM b₁ b₂ m a b A - 1 = eL a b * (put 2 A - 1) * eR b₁ b₂ m a b := by
  rw [← put_one 2]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [embM, eL, eR, put, top, B2.one, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem map_eL {E : Type} [Field E] (f : F →+* E) (a b : QA F δ) :
    (eL a b).map (mapQ f) = eL (mapQ f a) (mapQ f b) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [eL]

theorem map_eR {E : Type} [Field E] (f : F →+* E) (m a b : QA F δ) :
    (eR b₁ b₂ m a b).map (mapQ f) = eR b₁ b₂ (mapQ f m) (mapQ f a) (mapQ f b) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [eR, mapQ_cjQ]

theorem nP_pos (h1 : 0 < b₁) (h2 : 0 < b₂) {a b : QA ℚ δ} (h : nP b₁ b₂ a b ≠ 0) :
    0 < nP b₁ b₂ a b := by
  refine lt_of_le_of_ne ?_ h.symm
  unfold nP nq; positivity

end Field

/-! ## Bounds -/

section Bound

variable {v : Place} {δ : ℕ} {α β : Kv v}

theorem exists_ldp (A : M3 (QA (Kv v) δ)) : ∃ e : ℕ, LDp (-e) A := by
  obtain ⟨e, he⟩ := exists_vdeep_all fun t : Fin 3 × Fin 3 × Bool =>
    if t.2.2 then (A t.1 t.2.1).re else (A t.1 t.2.1).im
  exact ⟨e, fun i j => ⟨he (i, j, true), he (i, j, false)⟩⟩

theorem finite_not_ldp (A : M3 (QA ℚ δ)) :
    {v : Place | ¬ LDp 0 (A.map (mapQ (algebraMap ℚ (Kv v))))}.Finite := by
  refine (Set.finite_iUnion fun i : Fin 3 => Set.finite_iUnion fun j : Fin 3 =>
    (finite_not_vdeep (A i j).re).union (finite_not_vdeep (A i j).im)).subset fun v hv => ?_
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
  refine hv fun i j => ?_
  simp only [QDp, Matrix.map_apply, mapQ_re, mapQ_im, eq_ratCast]
  exact h i j

/-- A loss, zero at almost all places, for a rational matrix. -/
theorem exists_loss (A : M3 (QA ℚ δ)) : ∃ e : Place → ℕ, {v | e v ≠ 0}.Finite ∧
    ∀ v, LDp (-(e v)) (A.map (mapQ (algebraMap ℚ (Kv v)))) := by
  classical
  refine ⟨fun v => if LDp 0 (A.map (mapQ (algebraMap ℚ (Kv v)))) then 0
    else (exists_ldp (A.map (mapQ (algebraMap ℚ (Kv v))))).choose, ?_, fun v => ?_⟩
  · exact (finite_not_ldp A).subset fun v hv h => hv (ite_eq_left h)
  · dsimp only
    split_ifs with h
    · simpa using h
    · exact (exists_ldp _).choose_spec

theorem bdp_of_cdp' {n : ℤ} {e : ℕ} {c : Kv v} (hc : VDeep v (-e) c) {u : Quat α β}
    (h : CDp (n + e) (u - 1)) :
    LDp n (put 2 (bq (δ := δ) 1 c u) - 1) := by
  have h' : LDp (n + e) (put 2 (bq (δ := δ) ((1 : ℕ) : Kv v) ((1 : ℕ) : Kv v) u) - 1) :=
    (ldp_put 2 _).2 (bdp_of_cdp 1 1 h)
  rw [Nat.cast_one] at h'
  have hle : n ≤ n + e := by omega
  obtain ⟨h1, h2, h3, h4⟩ := (ldp_put 2 _).1 h'
  refine (ldp_put 2 _).2 ⟨h1.mono hle, ?_, h3.mono hle, h4.mono hle⟩
  have : (bq (δ := δ) 1 c u).q = sc c * (bq (δ := δ) 1 1 u).q := by ext <;> simp [bq]
  change QDp n (bq (δ := δ) 1 c u).q
  rw [this]
  have := QDp.mul (x := sc c) ⟨hc, vdeep_zero _⟩ h2
  rwa [show -(e : ℤ) + (n + e) = n by ring] at this

end Bound

/-! ## The rational plane -/

/-- A rational vector `(0, a, b)` of positive norm. -/
structure Pl (Z : Setup) where
  a : Z.K
  b : Z.K
  pos : 0 < nP Z.b₁ Z.b₂ a b

namespace Pl

variable {Z : Setup} (P : Pl Z)

/-- `(-δ, -n)_ℚ`. -/
abbrev alg : Full.Alg where
  k := ℚ
  a := -(Z.δ : ℚ)
  b := -(nP Z.b₁ Z.b₂ P.a P.b)
  aniso := aniso_neg (Nat.cast_pos.2 Z.pos.1) P.pos

abbrev setup : Full.Setup where
  toAlg := P.alg
  O := (Full.Algebra.existsMaxOrder P.alg).choose
  maxO := (Full.Algebra.existsMaxOrder P.alg).choose_spec
  S := {Z.p}

theorem loc_a (v : Place) : algebraMap ℚ (Kv v) P.alg.a = -(Z.δ : Kv v) := by simp

theorem bg : QInputs.Bg P.setup := by
  refine QLib.bg _ (fun v hv => ?_) (Finset.singleton_nonempty _)
  rw [Finset.mem_singleton.1 hv]
  obtain ⟨r, hr⟩ := Z.splits
  intro ha
  have := congrArg QuaternionAlgebra.imI (ha ⟨r, 1, 0, 0⟩ (by
    change nrd (⟨r, 1, 0, 0⟩ : Quat (algebraMap ℚ (Kv Z.p) P.alg.a) _) = 0
    simp only [nrd, P.loc_a Z.p]
    linear_combination hr))
  exact one_ne_zero this

theorem ne : nP Z.b₁ Z.b₂ P.a P.b ≠ 0 := P.pos.ne'

theorem ne_loc (v : Place) : nP Z.b₁ Z.b₂ (Z.loc v P.a) (Z.loc v P.b) ≠ 0 := by
  rw [Setup.loc, map_nP]; exact (map_ne_zero _).2 P.ne

theorem loc_b (v : Place) : algebraMap ℚ (Kv v) P.alg.b =
    -(1 * nP Z.b₁ Z.b₂ (Z.loc v P.a) (Z.loc v P.b)) := by
  rw [Setup.loc, map_nP, one_mul, map_neg]

def hom : P.alg.G →* Z.G := embHom (F := ℚ) P.ne rfl (by rw [one_mul])

def gloc (v : Place) : P.alg.Gv v →* Z.Gloc v :=
  embHom (F := Kv v) (P.ne_loc v) (P.loc_a v) (P.loc_b v)

open Classical in
def loc (v : Place) : P.alg.Gv v →* Z.Gv v :=
  if hv : v = Z.p then 1 else (gvE hv).toMonoidHom.comp (P.gloc v)

theorem loc_eq {v : Place} (hv : v ≠ Z.p) (u : P.alg.Gv v) : P.loc v u = gvE hv (P.gloc v u) := by
  unfold loc; rw [dite_eq_right hv]; rfl

theorem toLoc_hom (v : Place) (u : P.alg.G) :
    Z.toLoc v (P.hom u) = P.loc v (P.alg.toLoc v u) := by
  by_cases hv : v = Z.p
  · subst hv; rw [gv_p (Z.toLoc _ _), gv_p (P.loc _ _)]
  · apply mat_inj
    change Z.lval _ = _
    rw [lval_toLoc hv, P.loc_eq hv]
    exact map_emb _ P.a P.b u.val

theorem exists_cmp : ∃ e : Place → ℕ, {v | e v ≠ 0}.Finite ∧
    ∀ v, v ≠ Z.p → ∀ (n : ℕ) (u : P.alg.Gv v),
      P.setup.InK v (n + e v) u → Z.InK v n (P.loc v u) := by
  obtain ⟨m, hm, hs⟩ := exists_sand P.setup.O P.setup.isOrder
  obtain ⟨e1, f1, h1⟩ := exists_loss (eL P.a P.b)
  obtain ⟨e2, f2, h2⟩ := exists_loss (eR Z.b₁ Z.b₂ (sc (nP Z.b₁ Z.b₂ P.a P.b)⁻¹) P.a P.b)
  obtain ⟨e3, f3, h3⟩ := exists_loss (fun _ _ => sc (nP Z.b₁ Z.b₂ P.a P.b) : M3 Z.K)
  refine ⟨fun v => e1 v + e2 v + e3 v + m.factorization v.prime, ?_, fun v hv n u hu => ?_⟩
  · refine (((f1.union f2).union f3).union (finite_dvd hm)).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    exact hv (by simp [c1, c2, c3, Nat.factorization_eq_zero_of_not_dvd c4])
  · dsimp only at hu
    rw [← add_assoc, Full.Algebra.inK_iff] at hu
    have hd := cdp_of_deep hm (hs v) hu
    have hc : VDeep v (-(e3 v)) (nP Z.b₁ Z.b₂ (Z.loc v P.a) (Z.loc v P.b)) := by
      rw [Setup.loc, map_nP]; exact (h3 v 0 0).1
    have hb := bdp_of_cdp' (δ := Z.δ) (n := n + e1 v + e2 v) hc (cdp_mono hd (by push_cast; omega))
    have l1 := h1 v
    have l2 := h2 v
    rw [map_eL] at l1
    rw [map_eR] at l2
    have em : mapQ (algebraMap ℚ (Kv v)) (sc (nP Z.b₁ Z.b₂ P.a P.b)⁻¹ : Z.K) =
        sc (nP Z.b₁ Z.b₂ (Z.loc v P.a) (Z.loc v P.b))⁻¹ := by
      rw [Setup.loc, map_nP]; ext <;> simp
    rw [em] at l2
    rw [inK_iff, P.loc_eq hv, mat_gvE, gloc, mat_embHom, emb, embM_sub_one]
    exact ((l1.mul hb).mul l2).mono (by omega)

/-- Strong approximation in the plane `P` at one place. -/
theorem approx (T : Finset Place) {v : Place} (hvT : v ∈ T) (t : P.alg.Gv v) (n : ℕ) :
    ∃ x : Z.G, Z.InK v n ((P.loc v t)⁻¹ * Z.toLoc v x) ∧
      (∀ w ∈ T, w ≠ v → Z.InK w n (Z.toLoc w x)) ∧ ∀ w ∉ T, Z.InK w 0 (Z.toLoc w x) := by
  classical
  obtain ⟨e, he, hcmp⟩ := P.exists_cmp
  let U : Finset Place := (T ∪ he.toFinset).erase Z.p
  have hU : ∀ w ∈ U, w ≠ Z.p := fun w hw => Finset.ne_of_mem_erase hw
  let s : ∀ w : Place, P.alg.Gv w := Pi.mulSingle v t
  let d : Place → ℕ := fun w => (if w ∈ T then n else 0) + e w
  obtain ⟨l, hl⟩ := exists_lev P.setup U (fun w hw h => hU w hw (Finset.mem_singleton.1 h))
    (U.sup d)
  obtain ⟨u, hu1, hu2⟩ := P.bg.approx (U.subtype fun w => w ∉ P.setup.S) (fun w => s w.1) l
  have key : ∀ w, w ∈ T ∨ e w ≠ 0 → Z.InK w (if w ∈ T then n else 0)
      ((P.loc w (s w))⁻¹ * Z.toLoc w (P.hom u)) := by
    intro w hw
    by_cases hp : w = Z.p
    · subst hp; exact inK_at_p _ _
    have hwU : w ∈ U := Finset.mem_erase.2 ⟨hp, Finset.mem_union.2
      (hw.imp id fun h => (Set.Finite.mem_toFinset _).2 h)⟩
    have := hu1 ⟨w, fun h => hp (Finset.mem_singleton.1 h)⟩ (Finset.mem_subtype.2 hwU)
    rw [P.toLoc_hom, ← map_inv, ← map_mul]
    exact hcmp w hp _ _ (P.bg.grp.2.2.2.1.anti w _ _ _
      ((Finset.le_sup (f := d) hwU).trans (hl w hwU)) this)
  have other : ∀ w, w ≠ v → Z.InK w (if w ∈ T then n else 0) (Z.toLoc w (P.hom u)) := by
    intro w hwv
    by_cases hw : w ∈ T ∨ e w ≠ 0
    · have := key w hw
      rwa [show s w = 1 from Pi.mulSingle_eq_of_ne hwv _, map_one, inv_one, one_mul] at this
    rw [not_or] at hw
    rw [ite_eq_right hw.1]
    by_cases hp : w = Z.p
    · subst hp; exact inK_at_p _ _
    have := hu2 ⟨w, fun h => hp (Finset.mem_singleton.1 h)⟩ fun h => by
      rcases Finset.mem_union.1 (Finset.mem_of_mem_erase (Finset.mem_subtype.1 h)) with h | h
      · exact hw.1 h
      · exact hw.2 ((Set.Finite.mem_toFinset _).1 h)
    rw [P.toLoc_hom]
    exact hcmp w hp 0 _ (by rw [not_not.1 hw.2]; exact this)
  refine ⟨P.hom u, ?_, fun w hw hwv => ?_, fun w hw => ?_⟩
  · have := key v (Or.inl hvT)
    rwa [show s v = t from Pi.mulSingle_eq_same v t, ite_eq_left hvT] at this
  · have := other w hwv; rwa [ite_eq_left hw] at this
  · have := other w fun h => hw (h ▸ hvT); rwa [ite_eq_right hw] at this

end Pl

end

end PlaneLib
