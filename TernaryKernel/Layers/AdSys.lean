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

public import TernaryKernel.Core.Defs
public import TernaryKernel.Layers.Loc
public import TernaryKernel.Completion.Build

/-!
# The local groups and the adelic system of a setup
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel CoreLib Filter Topology
open Abs
open scoped Matrix

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Depth in `K_v` -/

/-- `x ∈ p^n ℤ_v[√-δ]`. -/
def QDp (n : ℕ) (x : Z.Kloc v) : Prop := Dp v n x.re ∧ Dp v n x.im

theorem QDp.zero (n : ℕ) : QDp n (0 : Z.Kloc v) := ⟨Dp.zero n, Dp.zero n⟩

theorem QDp.one : QDp 0 (1 : Z.Kloc v) :=
  ⟨Dp.zero_iff.2 (one_mem _), Dp.zero 0⟩

theorem QDp.add {n : ℕ} {x y : Z.Kloc v} (hx : QDp n x) (hy : QDp n y) : QDp n (x + y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

theorem QDp.sub {n : ℕ} {x y : Z.Kloc v} (hx : QDp n x) (hy : QDp n y) : QDp n (x - y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

theorem QDp.mono {m n : ℕ} {x : Z.Kloc v} (h : m ≤ n) (hx : QDp n x) : QDp m x :=
  ⟨hx.1.mono h, hx.2.mono h⟩

theorem QDp.mul {m n : ℕ} {x y : Z.Kloc v} (hx : QDp m x) (hy : QDp n y) :
    QDp (m + n) (x * y) := by
  constructor
  · rw [QuadraticAlgebra.re_mul, mul_assoc]
    exact (hx.1.mul hy.1).add ((hx.2.mul hy.2).mul_left (neg_mem (natCast_mem _ _)))
  · rw [QuadraticAlgebra.im_mul]
    simp only [zero_mul, add_zero]
    exact (hx.1.mul hy.2).add (hx.2.mul hy.1)

theorem QDp.sum {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Z.Kloc v}
    (h : ∀ i ∈ s, QDp n (f i)) : QDp n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (QDp n) (fun _ _ => QDp.add) (QDp.zero n) h

/-- Every entry of `A` lies in `p^n ℤ_v[√-δ]`. -/
def MQDp (n : ℕ) (A : M3 (Z.Kloc v)) : Prop := ∀ i j, QDp n (A i j)

theorem MQDp.mul {m n : ℕ} {A B : M3 (Z.Kloc v)} (hA : MQDp m A) (hB : MQDp n B) :
    MQDp (m + n) (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact QDp.sum fun k _ => (hA i k).mul (hB k j)

theorem MQDp.sub {n : ℕ} {A B : M3 (Z.Kloc v)} (hA : MQDp n A) (hB : MQDp n B) :
    MQDp n (A - B) := fun i j => (hA i j).sub (hB i j)

theorem MQDp.add {n : ℕ} {A B : M3 (Z.Kloc v)} (hA : MQDp n A) (hB : MQDp n B) :
    MQDp n (A + B) := fun i j => (hA i j).add (hB i j)

theorem mqdp_one : MQDp 0 (1 : M3 (Z.Kloc v)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [QDp.one, QDp.zero 0]

theorem inK_iff {n : ℕ} {g : Z.Gv v} : Z.InK v n g ↔ MQDp n (Z.lval g - 1) :=
  forall_congr' fun _ => forall_congr' fun _ => and_congr Dp.vdeep.symm Dp.vdeep.symm

@[simp] theorem lval_mul (g h : Z.Gv v) : Z.lval (g * h) = Z.lval g * Z.lval h := rfl
@[simp] theorem lval_one : Z.lval (1 : Z.Gv v) = 1 := rfl
theorem lval_mul_inv (g : Z.Gv v) : Z.lval g * Z.lval g⁻¹ = 1 := by rw [← lval_mul]; simp
theorem lval_inv_mul (g : Z.Gv v) : Z.lval g⁻¹ * Z.lval g = 1 := by rw [← lval_mul]; simp

theorem Gv_ext {g h : Z.Gv v} (e : Z.lval g = Z.lval h) : g = h := Subtype.ext (Subtype.ext e)

theorem mqdp_of_inK {g : Z.Gv v} (h : Z.InK v 0 g) : MQDp 0 (Z.lval g) := by
  simpa using (inK_iff.1 h).add mqdp_one

theorem inK_of_mqdp {g : Z.Gv v} (h : MQDp 0 (Z.lval g)) : Z.InK v 0 g :=
  inK_iff.2 (h.sub mqdp_one)

/-- The scalar `p^n` in `K_v`. -/
def qs (Z : Setup) (v : Place) (n : ℕ) : Z.Kloc v := ⟨(pp v n : Kv v), 0⟩

theorem re_qs_mul (n : ℕ) (x : Z.Kloc v) : (qs Z v n * x).re = pp v n * x.re := by
  change pp v n * x.re + _ * 0 * x.im = _; ring
theorem im_qs_mul (n : ℕ) (x : Z.Kloc v) : (qs Z v n * x).im = pp v n * x.im := by
  change pp v n * x.im + 0 * x.re + 0 * 0 * x.im = _; ring

theorem qs_add (m n : ℕ) : qs Z v (m + n) = qs Z v m * qs Z v n := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [re_qs_mul]; exact pp_add m n
  · rw [im_qs_mul]; exact (mul_zero _).symm

theorem qdp_qs_mul {m n : ℕ} {x : Z.Kloc v} : QDp (m + n) (qs Z v m * x) ↔ QDp n x := by
  rw [QDp, re_qs_mul, im_qs_mul, Dp.pp_mul, Dp.pp_mul]; rfl

theorem exists_qdp (x : Z.Kloc v) : ∃ k, QDp 0 (qs Z v k * x) := by
  obtain ⟨a, ha⟩ := exists_pow_mul_mem_Ov v x.re
  obtain ⟨b, hb⟩ := exists_pow_mul_mem_Ov v x.im
  refine ⟨a + b, ?_⟩
  rw [QDp, re_qs_mul, im_qs_mul, Dp.zero_iff, Dp.zero_iff, pp_add]
  constructor
  · rw [mul_comm (pp v a), mul_assoc]; exact mul_mem (pp_mem b) ha
  · rw [mul_assoc]; exact mul_mem (pp_mem a) hb

theorem exists_common {ι : Type*} [Finite ι] {P : ι → ℕ → Prop}
    (hmono : ∀ i m n, m ≤ n → P i m → P i n) (h : ∀ i, ∃ k, P i k) : ∃ k, ∀ i, P i k := by
  have := Fintype.ofFinite ι
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun i => hmono i _ _ (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩

theorem qdp_qs_mono {m n : ℕ} {x : Z.Kloc v} (h : m ≤ n) (hx : QDp 0 (qs Z v m * x)) :
    QDp 0 (qs Z v n * x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, qs_add, mul_assoc]
  have := qdp_qs_mul (m := k) |>.2 hx
  exact this.mono (Nat.zero_le _)

theorem exists_mqdp (A : M3 (Z.Kloc v)) : ∃ k, MQDp 0 (qs Z v k • A) := by
  obtain ⟨k, hk⟩ := exists_common (P := fun (ij : Fin 3 × Fin 3) k => QDp 0 (qs Z v k * A ij.1 ij.2))
    (fun _ _ _ => qdp_qs_mono) fun ij => exists_qdp _
  exact ⟨k, fun i j => hk (i, j)⟩

theorem exists_conj_inK (g : Z.Gv v) (k : ℕ) :
    ∃ l : ℕ, ∀ h, Z.InK v l h → Z.InK v k (g * h * g⁻¹) := by
  obtain ⟨a, ha⟩ := exists_mqdp (Z.lval g)
  obtain ⟨b, hb⟩ := exists_mqdp (Z.lval g⁻¹)
  refine ⟨a + b + k, fun h hh => inK_iff.2 fun i j => ?_⟩
  have H : MQDp (a + b + k) ((qs Z v a • Z.lval g) * (Z.lval h - 1) * (qs Z v b • Z.lval g⁻¹)) := by
    simpa using (ha.mul (inK_iff.1 hh)).mul hb
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul] at H
  have e2 : Z.lval (g * h * g⁻¹) - 1 = Z.lval g * (Z.lval h - 1) * Z.lval g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, lval_mul_inv]; rfl
  rw [← qs_add] at H
  rw [e2]
  exact qdp_qs_mul.1 (H i j)

theorem eq_zero_of_dp {x : Kv v} (h : ∀ k, Dp v k x) : x = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hne) (norm_prime_lt_one v)
  have : ‖x‖ ≤ ‖(v.prime : Kv v) ^ k‖ := by
    rw [Valued.toNormedField.norm_le_iff, valued_prime_pow]; exact Dp.vdeep.1 (h k)
  rw [norm_pow] at this
  exact absurd (this.trans_lt hk) (lt_irrefl _)

/-- `K_v(k)` as a subgroup. -/
def Kloc (hO : OrderApi Z) (v : Place) (k : ℕ) : Subgroup (Z.Gv v) := (hO.subgroup v k).choose

theorem mem_Kloc {hO : OrderApi Z} {k : ℕ} {g : Z.Gv v} : g ∈ Kloc hO v k ↔ Z.InK v k g :=
  (hO.subgroup v k).choose_spec.1 g

theorem conj_mem_Kloc {hO : OrderApi Z} {k : ℕ} {c g : Z.Gv v} (hc : Z.InK v 0 c)
    (hg : g ∈ Kloc hO v k) : c * g * c⁻¹ ∈ Kloc hO v k :=
  (hO.subgroup v k).choose_spec.2 c g hc hg

theorem inKn_one {g : Z.Gv v} : Z.InKn v 1 g ↔ Z.InK v 0 g := by simp [Setup.InKn]

theorem toLoc_p (g : Z.G) : Z.toLoc Z.p g = 1 := by
  simp [Setup.toLoc]

theorem lval_toLoc (h : v ≠ Z.p) (g : Z.G) : Z.lval (Z.toLoc v g) = (CoreLib.mat g).map (Z.loc v) := by
  unfold Setup.toLoc
  rw [dite_eq_right h]; rfl

theorem finite_not_mem_Ov (q : ℚ) : {v : Place | algebraMap ℚ (Kv v) q ∉ Ov v}.Finite :=
  (placesOf q.den).finite_toSet.subset fun v hv =>
    (mem_placesOf q.den_ne_zero).2 (by_contra fun hd => hv ((rat_mem_Ov_iff v q).2 hd))

theorem finite_not_inK (g : Z.G) : {v : Place | ¬ Z.InK v 0 (Z.toLoc v g)}.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (finite_not_mem_Ov (CoreLib.mat g i j).re).union
      (finite_not_mem_Ov (CoreLib.mat g i j).im)).subset fun v hv => ?_
  by_contra hn
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists,
    not_not] at hn
  refine hv (inK_of_mqdp ?_)
  by_cases hp : v = Z.p
  · subst hp; rw [toLoc_p]; exact mqdp_one
  · rw [lval_toLoc hp]
    exact fun i j => ⟨Dp.zero_iff.2 (hn i j).1, Dp.zero_iff.2 (hn i j).2⟩

variable (Z) in
/-- The adelic system of `Z`. -/
def sys (hO : OrderApi Z) : Sys Place Lev Z.G Z.Gv where
  K v n := Kloc hO v (n.1.factorization v.prime)
  one := lev1
  le_one v n g hg := mem_Kloc.2 (hO.anti v _ _ g (by simp [lev1]) (mem_Kloc.1 hg))
  inter m n := ⟨⟨m.1 * n.1, mul_ne_zero m.2 n.2⟩, fun v g hg =>
    ⟨mem_Kloc.2 (hO.anti v _ _ g (fac_le_mul m.2 n.2 _) (mem_Kloc.1 hg)),
      mem_Kloc.2 (hO.anti v _ _ g (by
        change _ ≤ (m.1 * n.1).factorization _
        rw [mul_comm]; exact fac_le_mul n.2 m.2 _) (mem_Kloc.1 hg))⟩⟩
  supp n := placesOf n.1
  supp_spec n v hv := by
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (mem_placesOf n.2).2 hv)]
    simp [lev1]
  normal v n k hk h hh := conj_mem_Kloc (inKn_one.1 (mem_Kloc.1 hk)) hh
  conj v g n := by
    obtain ⟨l, hl⟩ := exists_conj_inK g (n.1.factorization v.prime)
    exact ⟨levPow v l, fun h hh => mem_Kloc.2 (hl h (by
      have := mem_Kloc.1 hh; rwa [levPow_fac] at this))⟩
  sep v g hg := Gv_ext (sub_eq_zero.1 (Matrix.ext fun i j => by
    have H : ∀ k, QDp k ((Z.lval g - 1) i j) := fun k => by
      have := mem_Kloc.1 (hg (levPow v k)); rw [levPow_fac] at this
      exact inK_iff.1 this i j
    exact QuadraticAlgebra.ext (eq_zero_of_dp fun k => (H k).1) (eq_zero_of_dp fun k => (H k).2)))
  loc := Z.toLoc
  fin g := (finite_not_inK g).subset fun v hv h => hv (mem_Kloc.2 (inKn_one.2 h))

variable {hO : OrderApi Z}

theorem mem_sysK {n : Lev} {g : Z.Gv v} : g ∈ (sys Z hO).K v n ↔ Z.InKn v n.1 g := mem_Kloc (hO := hO)

theorem mem_sysK1 {g : Z.Gv v} : g ∈ (sys Z hO).K v (sys Z hO).one ↔ Z.InK v 0 g :=
  (mem_Kloc (hO := hO)).trans inKn_one

theorem gamma_eq (hO : OrderApi Z) : Z.Gam = (sys Z hO).gam (sys Z hO).one := by
  ext g
  rw [hO.mem_gamma, Sys.mem_gam]
  exact forall_congr' fun v => mem_sysK1.symm

theorem mem_gam_iff (n : Lev) (g : Z.G) : g ∈ (sys Z hO).gam n ↔ Z.InNO n.1 g :=
  (Sys.mem_gam _).trans (forall_congr' fun _ => mem_sysK)

/-! ## Compactness -/

/-- Coordinates of a matrix over `K_v`. -/
abbrev Co (v : Place) : Type := M3 (Kv v) × M3 (Kv v)

/-- The coordinates of `A`. -/
def enc (A : M3 (Z.Kloc v)) : Co v := (A.map (·.re), A.map (·.im))

/-- The matrix with coordinates `w`. -/
def dec (Z : Setup) (w : Co v) : M3 (Z.Kloc v) := Matrix.of fun i j => ⟨w.1 i j, w.2 i j⟩

theorem dec_enc (A : M3 (Z.Kloc v)) : dec Z (enc A) = A := rfl
theorem enc_dec (w : Co v) : enc (dec Z w) = w := rfl

/-- Multiplication in coordinates. -/
def cmul (δ : ℕ) (w w' : Co v) : Co v :=
  (w.1 * w'.1 - (δ : Kv v) • (w.2 * w'.2), w.1 * w'.2 + w.2 * w'.1)

theorem enc_mul (A B : M3 (Z.Kloc v)) : enc (A * B) = cmul Z.δ (enc A) (enc B) := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
  · change ((A * B) i j).re = (A.map (·.re) * B.map (·.re)) i j -
      (Z.δ : Kv v) * (A.map (·.im) * B.map (·.im)) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_add, Matrix.map_apply]
    ring
  · change ((A * B) i j).im = (A.map (·.re) * B.map (·.im)) i j +
      (A.map (·.im) * B.map (·.re)) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.im_add, Matrix.map_apply]
    ring

/-- The determinant in coordinates. -/
def cdet (δ : ℕ) (w : Co v) : Kv v × Kv v :=
  let A := w.1; let B := w.2; let d : Kv v := -(δ : Kv v)
  let m : Kv v × Kv v → Kv v × Kv v → Kv v × Kv v :=
    fun x y => (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let e : Fin 3 → Fin 3 → Kv v × Kv v := fun i j => (A i j, B i j)
  m (m (e 0 0) (e 1 1)) (e 2 2) - m (m (e 0 0) (e 1 2)) (e 2 1) - m (m (e 0 1) (e 1 0)) (e 2 2) +
    m (m (e 0 1) (e 1 2)) (e 2 0) + m (m (e 0 2) (e 1 0)) (e 2 1) - m (m (e 0 2) (e 1 1)) (e 2 0)

theorem cdet_dec (w : Co v) : cdet Z.δ w = ((dec Z w).det.re, (dec Z w).det.im) := by
  simp only [cdet, dec, Matrix.det_fin_three, Matrix.of_apply, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, Prod.mk_sub_mk, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

/-- The form `gᵀ J τ(g)` in coordinates. -/
def cform (Z : Setup) (w : Co v) : Co v :=
  cmul Z.δ (cmul Z.δ (w.1ᵀ, w.2ᵀ) (enc (gram Z.b₁ Z.b₂ : M3 (Z.Kloc v)))) (w.1, -w.2)

theorem cform_dec (w : Co v) : cform Z w =
    enc ((dec Z w)ᵀ * gram Z.b₁ Z.b₂ * (dec Z w).map cjQ) := by
  rw [enc_mul, enc_mul]; rfl

theorem enc_inj : Function.Injective (enc (Z := Z) (v := v)) := fun A B h => by
  rw [← dec_enc A, h, dec_enc]

open Classical in
/-- The coordinates of elements of `G_v`. -/
def cset (Z : Setup) (v : Place) : Set (Co v) :=
  if v = Z.p then {enc (1 : M3 (Z.Kloc v))} else
    {w | cdet Z.δ w = (1, 0) ∧ cform Z w = enc (gram Z.b₁ Z.b₂ : M3 (Z.Kloc v))}

theorem continuous_cmul (δ : ℕ) {f g : Co v → Co v} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun w => cmul δ (f w) (g w) := by
  unfold cmul; fun_prop

open Classical in
theorem isClosed_cset : IsClosed (cset Z v) := by
  unfold cset; split_ifs
  · exact isClosed_singleton
  · refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const)
    · unfold cdet; fun_prop
    · unfold cform
      refine continuous_cmul _ (continuous_cmul _ ?_ continuous_const) ?_ <;> fun_prop

open Classical in
theorem mem_cset (g : Z.Gv v) : enc (Z.lval g) ∈ cset Z v := by
  unfold cset; split_ifs with hp
  · have : (g : SL3 (Z.Kloc v)) = 1 := by
      have h := g.2
      have e : Z.GvS v = ⊥ := hp ▸ Z.GvS_p
      exact Subgroup.mem_bot.1 (e ▸ h)
    exact congrArg (fun g : SL3 (Z.Kloc v) => enc (g : M3 (Z.Kloc v))) this
  · refine ⟨?_, ?_⟩
    · rw [cdet_dec (Z := Z), dec_enc, det_mat]; rfl
    · rw [cform_dec, dec_enc]
      have h : (g : SL3 (Z.Kloc v)) ∈ Z.Gloc v := Z.GvS_eq hp ▸ g.2
      exact congrArg enc h

open Classical in
theorem exists_of_mem_cset {w : Co v} (hw : w ∈ cset Z v) : ∃ g : Z.Gv v, enc (Z.lval g) = w := by
  unfold cset at hw; split_ifs at hw with hp
  · exact ⟨1, hw.symm⟩
  · obtain ⟨h1, h2⟩ := hw
    rw [cdet_dec] at h1
    have hd : (dec Z w).det = 1 := QuadraticAlgebra.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
    rw [cform_dec] at h2
    have h : (⟨dec Z w, hd⟩ : SL3 (Z.Kloc v)) ∈ Z.GvS v := by
      rw [Z.GvS_eq hp]; exact enc_inj h2
    exact ⟨⟨_, h⟩, rfl⟩

/-- Integral coordinates. -/
def box0 (v : Place) : Set (Co v) := {w | ∀ i j, w.1 i j ∈ Ov v ∧ w.2 i j ∈ Ov v}

theorem box0_eq : box0 v = (Set.univ.pi fun _ => Set.univ.pi fun _ => (Ov v : Set (Kv v))) ×ˢ
    (Set.univ.pi fun _ => Set.univ.pi fun _ => (Ov v : Set (Kv v))) := by
  ext w
  exact ⟨fun h => ⟨fun i _ j _ => (h i j).1, fun i _ j _ => (h i j).2⟩,
    fun h i j => ⟨h.1 i trivial j trivial, h.2 i trivial j trivial⟩⟩

theorem isCompact_box0 : IsCompact (box0 v) := by
  rw [box0_eq]
  have h : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 =>
      (Ov v : Set (Kv v))) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Ov v
  exact h.prod h

theorem isOpen_box0 : IsOpen (box0 v) := by
  rw [box0_eq]
  have h : IsOpen (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 =>
      (Ov v : Set (Kv v))) := isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ov v
  exact h.prod h

theorem enc_mem_box0 {A : M3 (Z.Kloc v)} : enc A ∈ box0 v ↔ MQDp 0 A :=
  forall_congr' fun _ => forall_congr' fun _ => and_congr Dp.zero_iff.symm Dp.zero_iff.symm

theorem isCompact_cset : IsCompact (box0 v ∩ cset Z v) := isCompact_box0.inter_right isClosed_cset

variable (Z) in
/-- Compactness of the groups `K_v`. -/
def cpt (hO : OrderApi Z) : (sys Z hO).Cpt where
  W := Co
  emb _ g := enc (Z.lval g)
  C v := box0 v ∩ cset Z v
  compact _ := isCompact_cset
  mem _ g hg := ⟨enc_mem_box0.2 (mqdp_of_inK (mem_sysK1.1 hg)), mem_cset g⟩
  lift v w hw := by
    obtain ⟨h1, h2⟩ := closure_minimal (t := box0 v ∩ cset Z v) (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨enc_mem_box0.2 (mqdp_of_inK (mem_sysK1.1 hg)), mem_cset g⟩)
      isCompact_cset.isClosed hw
    obtain ⟨g, rfl⟩ := exists_of_mem_cset h2
    exact ⟨g, mem_sysK1.2 (inK_of_mqdp (enc_mem_box0.1 h1)), rfl⟩
  ind v n g hg := by
    let k := n.1.factorization v.prime
    refine ⟨(fun c : Co v => (pp v k)⁻¹ • (c - enc (Z.lval g))) ⁻¹' box0 v,
      (isOpen_box0.preimage (by fun_prop)).mem_nhds ?_, fun h _ hh => ?_⟩
    · simp only [Set.mem_preimage, sub_self, smul_zero]
      exact fun i j => ⟨zero_mem (Ov v), zero_mem (Ov v)⟩
    · have hg' := mem_sysK1.1 (inv_mem hg)
      refine mem_sysK.2 (inK_iff.2 ?_)
      rw [lval_mul, ← lval_inv_mul g, ← mul_sub]
      have H : MQDp k (Z.lval h - Z.lval g) := fun i j => by
        have h1 := (hh i j).1; have h2 := (hh i j).2
        change (pp v k)⁻¹ * _ ∈ Ov v at h1 h2
        rw [mul_comm] at h1 h2
        exact ⟨h1, h2⟩
      simpa using (mqdp_of_inK hg').mul H

end

end LayerLib
