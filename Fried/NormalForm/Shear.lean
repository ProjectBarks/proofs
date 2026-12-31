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

public import Fried.Growth.Strip
public import Fried.NormalForm.Twist
public import Fried.NormalForm.Orient

/-! The cylinders of a realization as oriented annuli: every shear is a Dehn twist about the
core curve, positive for rows and negative for columns. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.NormalForm

open Set Filter Topology Fried.Growth Fried.Thurston

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

lemma isOpen_openStrip' : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
lemma isOpen_openSq : IsOpen openSq := isOpen_Ioo.prod isOpen_Ioo

/-- The length of the cylinder of `v`. -/
def lenR (G : HalfGluing A B Q) (v : A ⊕ B) : ℝ := per' G (ax v) (base G v)

lemma lenR_pos (v : A ⊕ B) : 0 < lenR G v := Nat.cast_pos.2 (per'_pos _ _)

/-- Height in the frame of axis `d` of height `t` in the oriented annulus. -/
def hgt (d : Bool) (t : ℝ) : ℝ := if d then 1 - t else t

@[simp] lemma hgt_hgt (d : Bool) (t : ℝ) : hgt d (hgt d t) = t := by cases d <;> simp [hgt]
@[simp] lemma hgt_half (d : Bool) : hgt d (1 / 2) = 1 / 2 := by cases d <;> norm_num [hgt]
lemma hgt_mem {d : Bool} {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : hgt d t ∈ Icc (0 : ℝ) 1 := by
  cases d; exacts [h, one_sub_mem h]
lemma hgt_mem' {d : Bool} {t : ℝ} : hgt d t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  cases d
  · rfl
  · exact ⟨fun h => by simpa [hgt] using one_sub_mem' h, one_sub_mem'⟩
@[fun_prop] lemma continuous_hgt (d : Bool) : Continuous (hgt d) := by
  unfold hgt; cases d <;> simp <;> fun_prop

variable (R : HalfRealization G S)

/-- The oriented parametrization of the cylinder of `v`. -/
def cyl (v : A ⊕ B) (z : Plane) : S := dev R (ax v) (base G v) (lenR G v * z.1, hgt (ax v) z.2)

@[fun_prop] lemma continuous_cyl (v : A ⊕ B) : Continuous (cyl R v) := by unfold cyl; fun_prop

lemma cyl_add (v : A ⊕ B) (m : ℤ) (θ t : ℝ) : cyl R v (θ + m, t) = cyl R v (θ, t) := by
  simp only [cyl]
  rw [mul_add, lenR, dev_per]

variable {R}

lemma nf_val (d : Bool) (z : Fr Q) (a b : ℝ) :
    ∃ i : ℤ, (nf G d z (a, b)).1 = (fwd G d ^ i) z ∧ (nf G d z (a, b)).2 = (a - i, b) := by
  rcases nf_cases (G := G) d z (a, b) with ⟨-, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact ⟨0, by simp, by simp⟩
  · simp only at h; subst h; exact ⟨1, by simp, by simp⟩

/-- Fibers of the developed cylinder. -/
lemma dev_fiber (d : Bool) (x : Fr Q) {s y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) {z : Fr Q} {r : Plane}
    (hr : r ∈ unitSq) (h : dev R d x (s, y) = P R d z r) :
    ∃ k : ℤ, ((fwd G d ^ k) x = z ∧ r = (s - k, y)) ∨
      ((fwd G d ^ k) x = halfTurn z ∧ r = turnPt (s - k, y)) := by
  have hy' := Ioo_subset_Icc_self hy
  obtain ⟨a, b⟩ := r
  set k := ⌊s⌋
  have hu : s - k ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  have hu' := Ico_subset_Icc_self hu
  rw [show s = k + (s - k) by ring, dev_apply R d x k hu' hy'] at h
  obtain ⟨-, e⟩ := nf_eq_of_P_eq d ⟨hu', hy'⟩ hr hy h
  obtain ⟨i, i1, i2⟩ := nf_val (G := G) d z a b
  rw [nf_of_ne d _ (p := (s - k, y)) hu.2.ne] at e
  simp only [Prod.ext_iff (x := nf G d z (a, b)), i1, i2] at e
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp only [Prod.mk.injEq] at e1 e2
    refine ⟨k - i, .inl ⟨?_, Prod.ext (by push_cast; linarith) e2.2⟩⟩
    apply (fwd G d ^ i).injective
    rw [← zpow_add_apply, add_sub_cancel, e1]
  · obtain ⟨j, j1, j2⟩ := nf_val (G := G) d (halfTurn ((fwd G d ^ k) x)) (1 - (s - k)) (1 - y)
    change _ = (nf G d _ (1 - (s - k), 1 - y)).1 at e1
    change _ = (nf G d _ (1 - (s - k), 1 - y)).2 at e2
    rw [j1, zpow_turn, ← zpow_add_apply] at e1
    rw [j2] at e2
    simp only [Prod.mk.injEq] at e2
    refine ⟨i + (-j + k), .inr ⟨?_, Prod.ext ?_ e2.2⟩⟩
    · rw [zpow_add_apply, ← halfTurn_halfTurn ((fwd G d ^ (-j + k)) x), ← e1, zpow_turn, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    · simp only [turnPt]; push_cast; linarith

lemma dev_fiber' (d : Bool) (x : Fr Q) {s s' y y' : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) (h : dev R d x (s, y) = dev R d x (s', y')) :
    y = y' ∧ ∃ m : ℤ, s' = s + per' G d x * m := by
  obtain ⟨j, u, hu, rfl⟩ := exists_int_add s'
  rw [dev_apply R d x j hu hy'] at h
  obtain ⟨k, ⟨e, e'⟩ | ⟨e, -⟩⟩ := dev_fiber d x hy ⟨hu, hy'⟩ h
  · simp only [Prod.mk.injEq] at e'
    have : (fwd G d ^ (k - j)) x = x := by
      apply (fwd G d ^ j).injective
      rw [← zpow_add_apply, add_sub_cancel, e]
    obtain ⟨m, hm⟩ := (zpow_eq_self_iff d x _).1 this
    refine ⟨e'.2.symm, -m, ?_⟩
    have : (k : ℝ) - j = per' G d x * m := by exact_mod_cast hm
    push_cast; linarith [e'.1]
  · exact (not_sameCycle_turn d _ (e ▸ (⟨k - j, by rw [← zpow_add_apply, sub_add_cancel]⟩ :
      (fwd G d).SameCycle ((fwd G d ^ j) x) ((fwd G d ^ k) x)))).elim

/-- A lift of the point `r` of the cell `z` to the developed cylinder. -/
lemma exists_dev (d : Bool) (x : Fr Q) {z : Fr Q} (hz : lab G d z.1 = lab G d x.1) :
    ∃ (k : ℤ) (c : Bool), ∀ r ∈ unitSq, dev R d x (k + (if c then turnPt r else r).1,
      (if c then turnPt r else r).2) = P R d z r := by
  rcases (cyc_iff d x z).2 hz.symm with ⟨k, rfl⟩ | ⟨k, hk⟩
  · exact ⟨k, false, fun r hr => dev_apply R d x k hr.1 hr.2⟩
  · refine ⟨-k, true, fun r hr => ?_⟩
    rw [zpow_turn] at hk
    subst hk
    have := turnPt_mem hr
    simp only [ite_true]
    rw [dev_apply R d x _ this.1 this.2, P_turn']

lemma cyl_inj (v : A ⊕ B) : ∀ p ∈ openStrip, ∀ q ∈ openStrip, cyl R v p = cyl R v q →
    p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n := by
  rintro ⟨θ, t⟩ ht ⟨θ', t'⟩ ht' h
  obtain ⟨e, m, hm⟩ := dev_fiber' _ _ (hgt_mem'.2 ht) (hgt_mem (Ioo_subset_Icc_self ht')) h
  refine ⟨by simpa using congrArg (hgt (ax v)) e, m, ?_⟩
  apply mul_left_cancel₀ (lenR_pos (G := G) v).ne'
  simp only [lenR] at hm ⊢
  linarith

lemma isOpen_cyl_image (v : A ⊕ B) : ∀ U ⊆ openStrip, IsOpen U → IsOpen (cyl R v '' U) := by
  intro U hU ho
  have hn := (lenR_pos (G := G) v).ne'
  refine isOpen_of_cells R fun q => ?_
  have hq : ∀ p, R.cell q p = P R (ax v) (q, false) (sw (ax v) p) := fun p => by rw [P, sw_sw]; rfl
  by_cases hl : lab G (ax v) q = lab G (ax v) (base G v).1
  · obtain ⟨k, c, hk⟩ := exists_dev (R := R) (ax v) (base G v) (z := (q, false)) hl
    let w : Plane → Plane := fun p => if c then turnPt (sw (ax v) p) else sw (ax v) p
    have hw : Continuous w := by
      cases c
      · exact continuous_sw _
      · exact (by unfold turnPt; fun_prop : Continuous turnPt).comp (continuous_sw _)
    have hwm : ∀ p ∈ unitSq, w p ∈ unitSq := fun p hp => by
      cases c; exacts [sw_mem.2 hp, turnPt_mem (sw_mem.2 hp)]
    let L : ℤ → Plane → Plane := fun m p =>
      ((k + (w p).1) / lenR G v + m, hgt (ax v) (w p).2)
    have hL : ∀ m, Continuous (L m) := fun m => by fun_prop
    have hc : ∀ m, ∀ p ∈ unitSq, cyl R v (L m p) = R.cell q p := fun m p hp => by
      simp only [L]
      rw [cyl_add, cyl, mul_div_cancel₀ _ hn, hgt_hgt, hq]
      exact hk _ (sw_mem.2 hp)
    refine ⟨⋃ m, L m ⁻¹' U, isOpen_iUnion fun m => ho.preimage (hL m), fun p hp => ?_⟩
    simp only [mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨⟨θ, t⟩, hz, e⟩
      obtain ⟨e1, m, hm⟩ := dev_fiber' _ _ (hgt_mem'.2 (hU hz)) (hwm p hp).2
        (e.trans (by rw [hq]; exact (hk _ (sw_mem.2 hp)).symm))
      refine ⟨-m, ?_⟩
      convert hz using 1
      refine Prod.ext ?_ (by simp only [L, ← e1, hgt_hgt])
      apply mul_left_cancel₀ hn
      simp only [L]
      rw [mul_add, mul_div_cancel₀ _ hn, hm]; simp only [lenR]; push_cast; ring
    · rintro ⟨m, hm⟩; exact ⟨_, hm, hc m p hp⟩
  · refine ⟨∅, isOpen_empty, fun p hp => ⟨?_, False.elim⟩⟩
    rintro ⟨⟨θ, t⟩, hz, e⟩
    rw [hq] at e
    obtain ⟨k, ⟨e1, -⟩ | ⟨e1, -⟩⟩ := dev_fiber _ _ (hgt_mem'.2 (hU hz)) (sw_mem.2 hp) e
    · exact hl (by have := lab_zpow (G := G) (ax v) k (base G v); rwa [e1] at this)
    · exact hl (by have := lab_zpow (G := G) (ax v) k (base G v); rwa [e1] at this)

variable (R)

lemma param_cell (q : Q) : Param (R.cell q) openSq :=
  ⟨isOpen_openSq, (R.continuousOn q).mono fun _ h => sq_sub h, fun p hp r hr e => by
    rcases eq_of_P_eq_open (R := R) false (x := (q, false)) (y := (q, false)) hp (sq_sub hr) e
      with ⟨-, e⟩ | ⟨e, -⟩
    exacts [e.symm, absurd e.symm (halfTurn_ne _)]⟩

lemma one_le_lenR (v : A ⊕ B) : 1 ≤ lenR G v := Nat.one_le_cast.2 (per'_pos _ _)

lemma int_eq_zero_of {l a : ℝ} {n : ℤ} (hl : 1 ≤ l) (h : l * a ∈ Ioo (0 : ℝ) 1)
    (h' : l * (a + n) ∈ Ioo (0 : ℝ) 1) : n = 0 := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  rw [mul_add] at h3 h4
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

lemma cyl_oriented (v : A ⊕ B) : ∃ p ∈ openStrip, S.PositiveAt (cyl R v) openStrip p := by
  have hn := lenR_pos (G := G) v
  set x := base G v
  obtain ⟨q, b, hx⟩ : ∃ q b, x = (q, b) := ⟨_, _, rfl⟩
  let M : Mat2 := match ax v, b with
    | false, false => !![lenR G v, 0; 0, 1]
    | false, true => !![-lenR G v, 0; 0, -1]
    | true, false => !![0, -1; lenR G v, 0]
    | true, true => !![0, 1; -lenR G v, 0]
  let c : Plane := match ax v, b with
    | false, false => (0, 0)
    | false, true => (1, 1)
    | true, false => (1, 0)
    | true, true => (0, 1)
  have hM : 0 < M.det := by
    simp only [M]; split <;> simpa [Matrix.det_fin_two_of]
  have hform : ∀ z : Plane, act M z + c =
      (HalfGluing.unturn (q, b) (sw (ax v) (lenR G v * z.1, hgt (ax v) z.2))).2 := by
    intro z; simp only [M, c]
    cases ax v <;> cases b <;> ext <;> simp [act, HalfGluing.unturn, turnPt, hgt] <;> ring
  let p : Plane := (1 / 2 / lenR G v, 1 / 2)
  have hp : lenR G v * p.1 = 1 / 2 := mul_div_cancel₀ _ hn.ne'
  let V : Set Plane := {z | lenR G v * z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1}
  have hV : IsOpen V := (isOpen_Ioo.preimage (continuous_const.mul continuous_fst)).inter
    isOpen_openStrip'
  have hpV : p ∈ V := ⟨by rw [hp]; exact half_mem', half_mem'⟩
  have hev : cyl R v =ᶠ[𝓝 p] fun z => R.cell q (act M z + c) := by
    filter_upwards [hV.mem_nhds hpV] with z hz
    rw [hform, cyl, dev_self R _ _ (Ioo_subset_Icc_self hz.1) (hgt_mem (Ioo_subset_Icc_self hz.2)),
      P]
    change R.pt x _ = _
    rw [hx]; rfl
  have H : Param (cyl R v) V := ⟨hV, (continuous_cyl R v).continuousOn, fun z hz w hw e => by
    obtain ⟨⟨z1, z2⟩, hz⟩ := hz
    obtain ⟨⟨w1, w2⟩, hw⟩ := hw
    obtain ⟨e1, n, e2⟩ := cyl_inj v z hz w hw e
    have := int_eq_zero_of (one_le_lenR v) ⟨z1, z2⟩ (n := n) (by rw [← e2]; exact ⟨w1, w2⟩)
    exact Prod.ext (by simp [e2, this]) e1⟩
  have hmid : act M p + c = (1 / 2, 1 / 2) := by
    rw [hform, hp]; simp only [p, hgt_half]
    cases ax v <;> cases b <;> norm_num [HalfGluing.unturn, turnPt]
  obtain ⟨e, he, hs, ho⟩ := (param_cell R q).pos_affine c hM (hmid ▸ R.oriented q) hev H hpV
  exact ⟨p, half_mem', e, he, hs, ((locDeg_of_orient ho).mono (V := seen e (cyl R v) openStrip) fun z hz => ⟨hz.1.2, hz.2⟩).orient⟩

/-- The cylinder of `v` as an oriented annulus. -/
def annulus (v : A ⊕ B) : Annulus S where
  param := cyl R v
  periodic p _ := by simpa using cyl_add R v 1 p.1 p.2
  continuousOn := (continuous_cyl R v).continuousOn
  injOn := cyl_inj v
  isOpen_image := isOpen_cyl_image v
  core := core R v
  core_eq θ := by rw [core_apply, cyl, hgt_half]; rfl
  oriented := cyl_oriented R v

lemma mem_inner_annulus (v : A ⊕ B) {x : Fr Q} (hx : lab G (ax v) x.1 = v) {p : Plane}
    (hp : p ∈ unitSq) (h2 : p.2 ∈ Ioo (0 : ℝ) 1) : P R (ax v) x p ∈ Ann.inner (annulus R v) := by
  obtain ⟨k, c, hk⟩ := exists_dev (R := R) (ax v) (base G v) (hx.trans (lab_base v).symm)
  set w := if c then turnPt p else p
  have hw : w.2 ∈ Ioo (0 : ℝ) 1 := by
    simp only [w]; split_ifs; exacts [one_sub_mem' h2, h2]
  refine ⟨((k + w.1) / lenR G v, hgt (ax v) w.2), hgt_mem'.2 hw, ?_⟩
  change cyl R v _ = _
  rw [cyl, mul_div_cancel₀ _ (lenR_pos v).ne', hgt_hgt]
  exact hk p hp

variable {R}

lemma isShear_apply {v : A ⊕ B} {f : S ≃ₜ S} (hf : R.IsShear v f) {x : Fr Q} {a b : ℝ}
    (hp : ((a, b) : Plane) ∈ unitSq) :
    (lab G (ax v) x.1 = v → f (P R (ax v) x (a, b)) = dev R (ax v) x (a + G.len v * b, b)) ∧
    (¬ lab G (ax v) x.1 = v → f (P R (ax v) x (a, b)) = P R (ax v) x (a, b)) := by
  obtain ⟨ha, hb⟩ := hp
  have h0 : 0 ≤ a + G.len v * b := add_nonneg ha.1 (mul_nonneg (Nat.cast_nonneg _) hb.1)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hf.1 x ((lab_eq_iff v x.1).1 h) a ha b hb
    cases v with
    | inl _ =>
      simp only at this
      rw [rowPt_eq R x ha.1 hb, rowPt_eq R x h0 hb, dev_self R _ x ha hb] at this; exact this
    | inr _ =>
      simp only at this
      rw [colPt_eq R x ha.1 hb, colPt_eq R x h0 hb, dev_self R _ x ha hb] at this; exact this
  · exact hf.2 x.1 (fun h' => h ((lab_eq_iff v x.1).2 h')) _
      (unturn_mem x (sw_mem.2 ⟨ha, hb⟩))

/-- The shear is unique. -/
lemma eq_shear {v : A ⊕ B} {f : S ≃ₜ S} (hf : R.IsShear v f) : f = shear R v := by
  ext s
  obtain ⟨x, ⟨a, b⟩, hp, rfl⟩ := exists_P R (ax v) s
  by_cases h : lab G (ax v) x.1 = v
  · rw [(isShear_apply hf hp).1 h, (isShear_apply (isShear R v) hp).1 h]
  · rw [(isShear_apply hf hp).2 h, (isShear_apply (isShear R v) hp).2 h]

variable (R)

/-- The shear is the linear twist in the annulus of the cylinder. -/
theorem isTwistIn_shear (v : A ⊕ B) :
    Ann.IsTwistIn (annulus R v) (linProf (sgn v.isLeft)) (shear R v) := by
  refine ⟨fun θ t ht => ?_, fun s hs => ?_⟩
  · rw [Ann.P_eq _ _ ht, Ann.P_eq _ _ ht]
    change shear R v (cyl R v _) = cyl R v _
    simp only [cyl]
    rw [shear_dev R (lab_base v) _ (hgt_mem ht)]
    cases v with
    | inl _ => congr 2; simp [linProf, sgn, hgt, ax, lenR]; ring
    | inr _ =>
      rw [← dev_per R _ _ (-1)]
      congr 2; simp [linProf, sgn, hgt, ax, lenR]; ring
  · obtain ⟨x, ⟨a, b⟩, hp, rfl⟩ := exists_P R (ax v) s
    by_cases h : lab G (ax v) x.1 = v
    · refine shear_side R v x hp.1 ?_
      by_contra hc
      push Not at hc
      exact hs (mem_inner_annulus R v h hp ⟨hp.2.1.lt_of_ne' hc.1, hp.2.2.lt_of_ne hc.2⟩)
    · exact shear_of_not R h hp

lemma core_sub_outer (v : A ⊕ B) : range (core R v) ⊆ Ann.outer (annulus R v) := by
  rintro _ ⟨θ, rfl⟩
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨(θ, 1 / 2), half_mem, ((annulus R v).core_eq θ).symm⟩

/-- Every shear is a Dehn twist about the core curve. -/
theorem isDehnTwist_of_isShear {v : A ⊕ B} {f : S ≃ₜ S} (hf : R.IsShear v f) :
    IsDehnTwist (core R v) v.isLeft f := by
  rw [eq_shear hf]
  exact isDehnTwist_of _ (SameClass.refl _) (core_sub_outer R v) (profile_lin _)
    (isTwistIn_shear R v)

end
end Fried.NormalForm
