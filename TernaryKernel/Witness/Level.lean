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

public import TernaryKernel.Witness.Place

/-! # Coordinates in `R[√-δ]`, local integrality and congruence subgroups -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! ## Coordinates -/

section Coord

variable {R S : Type} [CommRing R] [CommRing S] {δ : ℕ}

@[simp] theorem cjQ_re (x : QA R δ) : (cjQ x).re = x.re := rfl
@[simp] theorem cjQ_im (x : QA R δ) : (cjQ x).im = -x.im := rfl
@[simp] theorem cjQ_cjQ (x : QA R δ) : cjQ (cjQ x) = x := by ext <;> simp
@[simp] theorem mapQ_re (f : R →+* S) (x : QA R δ) : (mapQ f x).re = f x.re := rfl
@[simp] theorem mapQ_im (f : R →+* S) (x : QA R δ) : (mapQ f x).im = f x.im := rfl

theorem mapQ_cjQ (f : R →+* S) (x : QA R δ) : mapQ f (cjQ x) = cjQ (mapQ f x) := by ext <;> simp

theorem qa_re_mul (x y : QA R δ) : (x * y).re = x.re * y.re - δ * (x.im * y.im) := by
  simp; ring

theorem qa_im_mul (x y : QA R δ) : (x * y).im = x.re * y.im + x.im * y.re := by simp

@[simp] theorem qa_re_natCast (n : ℕ) : (n : QA R δ).re = n := by simp
@[simp] theorem qa_im_natCast (n : ℕ) : (n : QA R δ).im = 0 := by simp
@[simp] theorem qa_re_intCast (n : ℤ) : (n : QA R δ).re = n := by simp
@[simp] theorem qa_im_intCast (n : ℤ) : (n : QA R δ).im = 0 := by simp
@[simp] theorem qa_re_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QA R δ).re = OfNat.ofNat n := rfl
@[simp] theorem qa_im_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : QA R δ).im = 0 := rfl

theorem qa_re_sum {ι : Type} (s : Finset ι) (f : ι → QA R δ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' QuadraticAlgebra.re fun _ _ ↦ rfl) f s

theorem qa_im_sum {ι : Type} (s : Finset ι) (f : ι → QA R δ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (AddMonoidHom.mk' QuadraticAlgebra.im fun _ _ ↦ rfl) f s

end Coord

/-! ## Matrices of group elements -/

section Grp

variable {R : Type} [CommRing R] {H : Subgroup (SL3 R)}

@[simp] theorem mat_mul (g h : H) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : H) = 1 := rfl
theorem mat_inv (g : H) : mat g⁻¹ = (mat g).adjugate := rfl
theorem mat_mul_inv (g : H) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul]; simp
theorem mat_inv_mul (g : H) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul]; simp
theorem mat_inj : Function.Injective (mat (H := H)) := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
theorem det_mat (g : H) : (mat g).det = 1 := (g : SL3 R).2

theorem iso_mat {δ b₁ b₂ : ℕ} (g : SUq R δ b₁ b₂) :
    (mat g)ᵀ * gram b₁ b₂ * (mat g).map cjQ = gram b₁ b₂ := g.2

/-- The element of `SU` with underlying matrix `A`. -/
def mkSU {δ b₁ b₂ : ℕ} (A : M3 (QA R δ)) (hd : A.det = 1)
    (hi : Aᵀ * gram b₁ b₂ * A.map cjQ = gram b₁ b₂) : SUq R δ b₁ b₂ := ⟨⟨A, hd⟩, hi⟩

@[simp] theorem mat_mkSU {δ b₁ b₂ : ℕ} (A : M3 (QA R δ)) (hd : A.det = 1)
    (hi : Aᵀ * gram b₁ b₂ * A.map cjQ = gram b₁ b₂) : mat (mkSU A hd hi) = A := rfl

theorem gram_apply' (b₁ b₂ : ℕ) (i j : Fin 3) :
    (gram b₁ b₂ : M3 R) i j = if i = j then (![1, (b₁ : R), (b₂ : R)] i) else 0 :=
  Matrix.diagonal_apply _ _ _

end Grp

/-! ## Finite index from a finite labelling -/

/-- If a finite labelling of a set `P` separates the classes of a relation `Q`, finitely many
points of `P` meet every class. -/
theorem exists_finset_of_label {G α : Type} [Finite α] [One G] (P : G → Prop) (Q : G → G → Prop)
    (f : G → α) (h : ∀ c g, P c → P g → f c = f g → Q c g) :
    ∃ T : Finset G, ∀ g, P g → ∃ c ∈ T, Q c g := by
  classical
  have := Fintype.ofFinite α
  let s : α → G := fun a ↦ if h : ∃ g, P g ∧ f g = a then h.choose else 1
  refine ⟨Finset.univ.image s, fun g hg ↦ ⟨s (f g), Finset.mem_image_of_mem _ (by simp), ?_⟩⟩
  have hex : ∃ c, P c ∧ f c = f g := ⟨g, hg, rfl⟩
  simp only [s, dite_eq_left hex]
  exact h _ _ hex.choose_spec.1 hg hex.choose_spec.2

theorem finiteIndex_of_cover {G : Type} [Group G] (H : Subgroup G) (T : Finset G)
    (h : ∀ g, ∃ c ∈ T, c⁻¹ * g ∈ H) : H.FiniteIndex := by
  have : Finite (G ⧸ H) := by
    refine Finite.of_surjective (fun c : T ↦ (QuotientGroup.mk c.1 : G ⧸ H)) fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨c, hc, hcg⟩ := h g
    exact ⟨⟨c, hc⟩, QuotientGroup.eq.2 hcg⟩
  exact Subgroup.finiteIndex_of_finite_quotient

/-! ## Local depth -/

variable {v : Place} {δ : ℕ}

/-- Both coordinates lie in `p^n ℤ_v`. -/
def QDp {v : Place} {δ : ℕ} (n : ℤ) (x : QA (Kv v) δ) : Prop := VDeep v n x.re ∧ VDeep v n x.im

theorem qdp_zero (n : ℤ) : QDp n (0 : QA (Kv v) δ) := ⟨vdeep_zero n, vdeep_zero n⟩

theorem qdp_one : QDp 0 (1 : QA (Kv v) δ) := by
  simp only [QDp, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  exact ⟨vdeep_one, vdeep_zero _⟩

theorem qdp_natCast (m : ℕ) : QDp 0 (m : QA (Kv v) δ) := by
  simp only [QDp, qa_re_natCast, qa_im_natCast]; exact ⟨vdeep_natCast m, vdeep_zero _⟩

theorem qdp_intCast (m : ℤ) : QDp 0 (m : QA (Kv v) δ) := by
  simp only [QDp, qa_re_intCast, qa_im_intCast]; exact ⟨vdeep_intCast m, vdeep_zero _⟩

theorem QDp.add {n : ℤ} {x y : QA (Kv v) δ} (hx : QDp n x) (hy : QDp n y) : QDp n (x + y) :=
  ⟨VDeep.add hx.1 hy.1, VDeep.add hx.2 hy.2⟩

theorem QDp.sub {n : ℤ} {x y : QA (Kv v) δ} (hx : QDp n x) (hy : QDp n y) : QDp n (x - y) :=
  ⟨VDeep.sub hx.1 hy.1, VDeep.sub hx.2 hy.2⟩

theorem QDp.neg {n : ℤ} {x : QA (Kv v) δ} (hx : QDp n x) : QDp n (-x) :=
  ⟨VDeep.neg hx.1, VDeep.neg hx.2⟩

theorem QDp.mono {m n : ℤ} {x : QA (Kv v) δ} (hx : QDp n x) (h : m ≤ n) : QDp m x :=
  ⟨VDeep.mono hx.1 h, VDeep.mono hx.2 h⟩

theorem QDp.cj {n : ℤ} {x : QA (Kv v) δ} (hx : QDp n x) : QDp n (cjQ x) := ⟨hx.1, VDeep.neg hx.2⟩

theorem QDp.mul {m n : ℤ} {x y : QA (Kv v) δ} (hx : QDp m x) (hy : QDp n y) :
    QDp (m + n) (x * y) := by
  rw [QDp, qa_re_mul, qa_im_mul]
  exact ⟨VDeep.sub (VDeep.mul hx.1 hy.1) (VDeep.mul0 (vdeep_natCast δ) (VDeep.mul hx.2 hy.2)),
    VDeep.add (VDeep.mul hx.1 hy.2) (VDeep.mul hx.2 hy.1)⟩

theorem QDp.mul' {x y : QA (Kv v) δ} (hx : QDp 0 x) (hy : QDp 0 y) : QDp 0 (x * y) := by
  simpa using hx.mul hy

theorem qdp_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → QA (Kv v) δ}
    (h : ∀ i ∈ s, QDp n (f i)) : QDp n (∑ i ∈ s, f i) := by
  rw [QDp, qa_re_sum, qa_im_sum]
  exact ⟨vdeep_sum s fun i hi ↦ (h i hi).1, vdeep_sum s fun i hi ↦ (h i hi).2⟩

/-- Every entry has depth `n`. -/
def LDp {v : Place} {δ : ℕ} (n : ℤ) (A : M3 (QA (Kv v) δ)) : Prop := ∀ i j, QDp n (A i j)

theorem ldp_zero (n : ℤ) : LDp n (0 : M3 (QA (Kv v) δ)) := fun _ _ ↦ qdp_zero n

theorem ldp_one : LDp 0 (1 : M3 (QA (Kv v) δ)) := fun i j ↦ by
  rw [Matrix.one_apply]; split_ifs
  exacts [qdp_one, qdp_zero _]

theorem LDp.add {n : ℤ} {A B : M3 (QA (Kv v) δ)} (hA : LDp n A) (hB : LDp n B) : LDp n (A + B) :=
  fun i j ↦ (hA i j).add (hB i j)

theorem LDp.sub {n : ℤ} {A B : M3 (QA (Kv v) δ)} (hA : LDp n A) (hB : LDp n B) : LDp n (A - B) :=
  fun i j ↦ (hA i j).sub (hB i j)

theorem LDp.neg {n : ℤ} {A : M3 (QA (Kv v) δ)} (hA : LDp n A) : LDp n (-A) :=
  fun i j ↦ (hA i j).neg

theorem LDp.mono {m n : ℤ} {A : M3 (QA (Kv v) δ)} (hA : LDp n A) (h : m ≤ n) : LDp m A :=
  fun i j ↦ (hA i j).mono h

theorem LDp.mul {m n : ℤ} {A B : M3 (QA (Kv v) δ)} (hA : LDp m A) (hB : LDp n B) :
    LDp (m + n) (A * B) := fun i j ↦ by
  rw [Matrix.mul_apply]; exact qdp_sum _ fun k _ ↦ (hA i k).mul (hB k j)

theorem LDp.mul0 {n : ℤ} {A B : M3 (QA (Kv v) δ)} (hA : LDp 0 A) (hB : LDp n B) :
    LDp n (A * B) := by simpa using hA.mul hB

theorem LDp.mul0' {n : ℤ} {A B : M3 (QA (Kv v) δ)} (hA : LDp n A) (hB : LDp 0 B) :
    LDp n (A * B) := by simpa using hA.mul hB

/-- The subring `ℤ_v[√-δ]`. -/
def Ov (v : Place) (δ : ℕ) : Subring (QA (Kv v) δ) where
  carrier := {x | QDp 0 x}
  mul_mem' := QDp.mul'
  one_mem' := qdp_one
  add_mem' := QDp.add
  zero_mem' := qdp_zero 0
  neg_mem' := QDp.neg

theorem LDp.adjugate {A : M3 (QA (Kv v) δ)} (hA : LDp 0 A) : LDp 0 A.adjugate := by
  let B : M3 (Ov v δ) := Matrix.of fun i j ↦ ⟨A i j, hA i j⟩
  have hB : (Ov v δ).subtype.mapMatrix B = A := rfl
  rw [← hB, ← RingHom.map_adjugate]
  exact fun i j ↦ (B.adjugate i j).2

/-! ## Local groups -/

variable {Z : Setup}

theorem lval_toLoc (hv : v ≠ Z.p) (g : Z.G) : Z.lval (Z.toLoc v g) = (mat g).map (Z.loc v) := by
  unfold Setup.toLoc; rw [dite_eq_right hv]; rfl

theorem lval_toLoc_p (g : Z.G) : Z.lval (Z.toLoc Z.p g) = 1 := by
  unfold Setup.toLoc; rw [dite_eq_left rfl]; rfl

@[simp] theorem loc_re (x : Z.K) : (Z.loc v x).re = (x.re : Kv v) := eq_ratCast _ _
@[simp] theorem loc_im (x : Z.K) : (Z.loc v x).im = (x.im : Kv v) := eq_ratCast _ _

theorem inK_iff {n : ℕ} {g : Z.Gv v} : Z.InK v n g ↔ LDp n (mat g - 1) := Iff.rfl

theorem ldp_inv {g : Z.Gv v} (h : LDp 0 (mat g)) : LDp 0 (mat g⁻¹) := h.adjugate

theorem ldp_of_inK {n : ℕ} {g : Z.Gv v} (h : LDp n (mat g - 1)) : LDp 0 (mat g) := by
  simpa using (h.mono (Int.natCast_nonneg n)).add ldp_one

variable (Z v) in
/-- `K_v(n)` as a subgroup. -/
def Ksub (n : ℕ) : Subgroup (Z.Gv v) where
  carrier := {g | LDp n (mat g - 1)}
  one_mem' := by simpa using ldp_zero (v := v) (δ := Z.δ) n
  mul_mem' {g h} hg hh := by
    change LDp n (mat g * mat h - 1)
    rw [show mat g * mat h - 1 = mat g * (mat h - 1) + (mat g - 1) by noncomm_ring]
    exact ((ldp_of_inK hg).mul0 hh).add hg
  inv_mem' {g} hg := by
    change LDp n (mat g⁻¹ - 1)
    rw [show mat g⁻¹ - 1 = mat g⁻¹ * -(mat g - 1) by rw [neg_sub, mul_sub, mul_one, mat_inv_mul]]
    exact (ldp_inv (ldp_of_inK hg)).mul0 (LDp.neg hg)

theorem mem_Ksub {n : ℕ} {g : Z.Gv v} : g ∈ Ksub v Z n ↔ LDp n (mat g - 1) := Iff.rfl

theorem mem_Ksub0 {g : Z.Gv v} : g ∈ Ksub v Z 0 ↔ LDp 0 (mat g) :=
  ⟨ldp_of_inK, fun h ↦ h.sub ldp_one⟩

theorem conj_mem_Ksub {n : ℕ} {c g : Z.Gv v} (hc : c ∈ Ksub v Z 0) (hg : g ∈ Ksub v Z n) :
    c * g * c⁻¹ ∈ Ksub v Z n := by
  rw [mem_Ksub, mat_mul, mat_mul, show mat c * mat g * mat c⁻¹ - 1 =
    mat c * (mat g - 1) * mat c⁻¹ by rw [mul_sub, sub_mul, mul_one, mat_mul_inv]]
  exact ((mem_Ksub0.1 hc).mul0 hg).mul0' (ldp_inv (mem_Ksub0.1 hc))

theorem inv_mul_mem_Ksub {n : ℕ} {c g : Z.Gv v} (hc : LDp 0 (mat c))
    (h : LDp n (mat g - mat c)) : c⁻¹ * g ∈ Ksub v Z n := by
  rw [mem_Ksub, mat_mul, ← mat_inv_mul c, ← mul_sub]
  exact (ldp_inv hc).mul0 h

/-- A residue label of a local integer. -/
theorem exists_label (n : ℕ) : ∃ f : Kv v → ZMod (v.prime ^ n),
    ∀ x y, VDeep v 0 x → VDeep v 0 y → f x = f y → VDeep v n (x - y) := by
  classical
  have : NeZero (v.prime ^ n) := ⟨pow_ne_zero n (prime_prime v).ne_zero⟩
  let z : Kv v → ℤ := fun x ↦ if h : VDeep v 0 x then (exists_int_near h n).choose else 0
  have hz : ∀ x, VDeep v 0 x → VDeep v n (x - z x) := fun x hx ↦ by
    simp only [z, dite_eq_left hx]; exact (exists_int_near hx n).choose_spec
  refine ⟨fun x ↦ z x, fun x y hx hy hxy ↦ ?_⟩
  have hd : (v.prime : ℤ) ^ n ∣ z x - z y := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hxy.symm
  have := VDeep.add (VDeep.sub (hz x hx) (hz y hy)) ((vdeep_intCast_iff _ n).2 hd)
  convert this using 1; push_cast; ring

theorem exists_index (n : ℕ) : ∃ T : Finset (Z.Gv v), ∀ g, Z.InK v 0 g →
    ∃ c ∈ T, Z.InK v n (c⁻¹ * g) := by
  have : NeZero (v.prime ^ n) := ⟨pow_ne_zero n (prime_prime v).ne_zero⟩
  obtain ⟨f, hf⟩ := exists_label (v := v) n
  exact exists_finset_of_label (Z.InK v 0) (fun c g ↦ Z.InK v n (c⁻¹ * g))
    (fun g (p : Fin 3 × Fin 3) ↦ (f (mat g p.1 p.2).re, f (mat g p.1 p.2).im))
    fun c g hc hg h ↦ by
      have hc' := mem_Ksub0.1 hc
      have hg' := mem_Ksub0.1 hg
      refine inv_mul_mem_Ksub hc' fun i j ↦ ?_
      have := congrFun h (i, j)
      simp only [Prod.mk.injEq] at this
      exact ⟨hf _ _ (hg' i j).1 (hc' i j).1 this.1.symm, hf _ _ (hg' i j).2 (hc' i j).2 this.2.symm⟩

/-! ## Global integrality -/

theorem prime_ne_of_ne {w : Place} (h : w ≠ v) : w.prime ≠ v.prime := prime_injective.ne h

theorem not_dvd_prime {w : Place} (h : w ≠ v) : ¬ w.prime ∣ v.prime := fun hd ↦
  h (prime_injective ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1 hd))

theorem valued_other {w : Place} (h : w ≠ v) : Valued.v (v.prime : Kv w) = 1 :=
  valued_natCast_of_not_dvd (not_dvd_prime h)

/-- Scaling by a unit does not change depth. -/
theorem vdeep_unit_mul {c x : Kv v} {n : ℤ} (hc : Valued.v c = 1) :
    VDeep v n (c * x) ↔ VDeep v n x := by rw [VDeep, VDeep, map_mul, hc, one_mul]

theorem vdeep_of_pint {x : ℚ} (hx : PInt v.prime x) {w : Place} (hw : w ≠ v) :
    VDeep w 0 (x : Kv w) := by
  obtain ⟨k, a, h⟩ := hx
  have h' : (v.prime : Kv w) ^ k * x = a := by exact_mod_cast congrArg (Rat.cast (K := Kv w)) h
  rw [← vdeep_unit_mul (c := (v.prime : Kv w) ^ k) (by rw [map_pow, valued_other hw, one_pow]), h']
  exact vdeep_intCast a

theorem pint_of_vdeep {x : ℚ} (h : ∀ w : Place, w ≠ v → VDeep w 0 (x : Kv w)) :
    PInt v.prime x := by
  obtain ⟨k, hk⟩ := exists_vdeep (x : Kv v)
  obtain ⟨a, ha⟩ := exists_int_of_vdeep (q := (v.prime : ℚ) ^ k * x) fun w ↦ by
    push_cast
    by_cases hw : w = v
    · subst hw; simpa using (vdeep_zpow_mul (m := k) (n := -k)).2 hk
    · exact VDeep.mul' (VDeep.pow (vdeep_natCast _) k) (h w hw)
  exact ⟨k, a, ha.symm⟩

theorem pint_iff {x : ℚ} : PInt v.prime x ↔ ∀ w : Place, w ≠ v → VDeep w 0 (x : Kv w) :=
  ⟨fun h _ hw ↦ vdeep_of_pint h hw, pint_of_vdeep⟩

theorem mint_iff {A : M3 Z.K} : MInt Z.p.prime A ↔
    ∀ w : Place, w ≠ Z.p → LDp 0 (A.map (Z.loc w)) := by
  simp only [MInt, pint_iff (v := Z.p), LDp, QDp, Matrix.map_apply, loc_re, loc_im]
  exact ⟨fun h w hw i j ↦ ⟨(h i j).1 w hw, (h i j).2 w hw⟩,
    fun h i j ↦ ⟨fun w hw ↦ (h w hw i j).1, fun w hw ↦ (h w hw i j).2⟩⟩

theorem inK_p (n : ℕ) (g : Z.G) : Z.InK Z.p n (Z.toLoc Z.p g) := by
  change LDp n (Z.lval (Z.toLoc Z.p g) - 1)
  rw [lval_toLoc_p, sub_self]; exact ldp_zero n

theorem mem_gamma' (g : Z.G) : g ∈ Z.Gam ↔ ∀ v, Z.InK v 0 (Z.toLoc v g) := by
  rw [Z.mem_Gam, mint_iff, mint_iff]
  have key : ∀ w, w ≠ Z.p → (Z.InK w 0 (Z.toLoc w g) ↔ LDp 0 ((mat g).map (Z.loc w))) :=
    fun w hw ↦ by rw [← lval_toLoc hw]; exact mem_Ksub0
  constructor
  · intro h w
    by_cases hw : w = Z.p
    · subst hw; exact inK_p 0 g
    · exact (key w hw).2 (h.1 w hw)
  · intro h
    refine ⟨fun w hw ↦ (key w hw).1 (h w), fun w hw ↦ ?_⟩
    have := ldp_inv ((mem_Ksub0 (g := Z.toLoc w g)).1 (h w))
    rwa [← map_inv, show mat (Z.toLoc w g⁻¹) = _ from lval_toLoc hw g⁻¹] at this

theorem toLoc_mem_Ksub0 (g : Z.Gamma) : Z.toLoc v g ∈ Ksub v Z 0 := (mem_gamma' _).1 g.2 v

variable (Z) in
/-- `Γ(n)`. -/
def congSub (n : ℕ) : Subgroup Z.Gamma :=
  (⨅ v : Place, (Ksub v Z (n.factorization v.prime)).comap (Z.toLoc v)).subgroupOf _

theorem mem_congSub {n : ℕ} {g : Z.Gamma} : g ∈ congSub Z n ↔ Z.InNO n g := by
  simp only [congSub, Subgroup.mem_subgroupOf, Subgroup.mem_iInf, Subgroup.mem_comap]; rfl

theorem congSub_normal (n : ℕ) : (congSub Z n).Normal := ⟨fun g hg c ↦ by
  rw [mem_congSub] at *
  intro v
  change Z.toLoc v ((c : Z.G) * g * (c : Z.G)⁻¹) ∈ Ksub v Z _
  simpa using conj_mem_Ksub (toLoc_mem_Ksub0 c) (hg v)⟩

theorem congSub_finiteIndex {n : ℕ} (hn : n ≠ 0) : (congSub Z n).FiniteIndex := by
  classical
  let T := (finite_dvd hn).toFinset
  have : ∀ v : Place, NeZero (v.prime ^ n.factorization v.prime) :=
    fun v ↦ ⟨pow_ne_zero _ (prime_prime v).ne_zero⟩
  choose f hf using fun v : Place ↦ exists_label (v := v) (n.factorization v.prime)
  obtain ⟨C, hC⟩ := exists_finset_of_label (fun _ : Z.Gamma ↦ True)
    (fun c g ↦ c⁻¹ * g ∈ congSub Z n)
    (fun g (v : T) (p : Fin 3 × Fin 3) ↦
      (f v (mat (Z.toLoc v g) p.1 p.2).re, f v (mat (Z.toLoc v g) p.1 p.2).im))
    fun c g _ _ h ↦ by
      rw [mem_congSub]
      intro v
      change Z.toLoc v ((c : Z.G)⁻¹ * g) ∈ Ksub v Z _
      rw [map_mul, map_inv]
      have hc := mem_Ksub0.1 (toLoc_mem_Ksub0 (v := v) c)
      have hg := mem_Ksub0.1 (toLoc_mem_Ksub0 (v := v) g)
      by_cases hv : v.prime ∣ n
      · refine inv_mul_mem_Ksub hc fun i j ↦ ?_
        have := congrFun (congrFun h ⟨v, (Set.Finite.mem_toFinset _).2 hv⟩) (i, j)
        simp only [Prod.mk.injEq] at this
        exact ⟨hf v _ _ (hg i j).1 (hc i j).1 this.1.symm,
          hf v _ _ (hg i j).2 (hc i j).2 this.2.symm⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hv]
        exact mul_mem (inv_mem (toLoc_mem_Ksub0 c)) (toLoc_mem_Ksub0 g)
  exact finiteIndex_of_cover _ C fun g ↦ hC g trivial

end

end OrbitLib
