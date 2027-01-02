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

public import HomologyGrowth.Shared.IDat
public import HomologyGrowth.ReductionTheory.Comb

@[expose] public section

/-!
# Finitely many classes of thick configurations for `IDat`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory.IC

open Matrix Shared Dat

noncomputable section

variable {n a : ℕ}

theorem bil_fm (D : IDat n a) (j : Fin a) (x y : VQ n) :
    bil (D.fm (some j)) x y = bil D.Jm x (D.c j *ᵥ y) := by
  simp only [IDat.fm, bil, mulVec_mulVec]

variable {D : IDat n a}

theorem good_fm {L : Lat n} (h : D.Good L) (o : Option (Fin a)) {x y : VQ n} (hx : x ∈ L)
    (hy : y ∈ L) : IsI (bil (D.fm o) x y) := by
  cases o with
  | none => exact h.int hy x hx
  | some j => rw [bil_fm]; exact h.int (h.stab j y hy) x hx

def gram (D : IDat n a) (B : GQ n) : GQ n :=
  mkG ((gm B)ᵀ * D.Jm * gm B) (gi B * gi D.J * (gi B)ᵀ) (by
    calc (gm B)ᵀ * D.Jm * gm B * (gi B * gi D.J * (gi B)ᵀ)
        = (gm B)ᵀ * (D.Jm * ((gm B * gi B) * gi D.J)) * (gi B)ᵀ := by simp only [mul_assoc]
      _ = 1 := by rw [gm_gi, one_mul, gm_gi, mul_one, ← transpose_mul, gi_gm, transpose_one])

theorem gram_eq (B : GQ n) : gm (gram D B) = (gm B)ᵀ * D.Jm * gm B := rfl

/-- If `x ∈ dual (B L0)` then `G (B⁻¹ x) ∈ L0`. -/
theorem gram_dual {B : GQ n} {x : VQ n} (hx : x ∈ dual D.Jm (im B L0)) :
    gm (gram D B) *ᵥ gi B *ᵥ x ∈ L0 := by
  rw [gram_eq, mulVec_mulVec, mul_assoc, gm_gi, mul_one, ← mulVec_mulVec]
  exact (mem_dual_im D.symm B x).1 hx

theorem dual_gram {B : GQ n} {u : VQ n} (hu : u ∈ L0) :
    gm B *ᵥ gi (gram D B) *ᵥ u ∈ dual D.Jm (im B L0) := by
  rw [mem_dual_im D.symm, mulVec_mulVec, mulVec_mulVec, ← gram_eq, mulVec_mulVec, gm_gi, one_mulVec]
  exact hu

theorem gram_int {L : Lat n} (hL : D.Good L) {B : GQ n} (hB : im B L0 ≤ L) (o : Option (Fin a))
    (i j : Fin n) : IsI (((gm B)ᵀ * D.fm o * gm B) i j) := by
  rw [gram_apply]
  exact good_fm hL o (hB (mv_mem_im.2 (single_mem i))) (hB (mv_mem_im.2 (single_mem j)))

theorem abs_det_gram_le {L : Lat n} (hL : D.Good L) {P : GQ n} (hP : im P L0 = L) :
    |(gm (gram D P)).det| ≤ |(D.m : ℚ)| ^ n := by
  subst hP
  obtain ⟨Z, hZ⟩ := exists_mz (M := gm (gram D P)) (gram_int hL le_rfl none)
  obtain ⟨W, hW⟩ := exists_mz (M := (D.m : ℚ) • gi (gram D P)) (isI_of_maps fun u hu => by
    have := hL.idx _ (dual_gram hu)
    rw [mem_im, mulVec_smul, gi_gm_v] at this
    rwa [smul_mulVec, Int.cast_smul_eq_zsmul])
  have e : (gm (gram D P)).det * (mz W).det = (D.m : ℚ) ^ n := by
    rw [← det_mul, hW, Matrix.mul_smul, gm_gi, det_smul]; simp
  rw [← hZ, det_mz, det_mz] at e
  rw [← hZ, det_mz]
  have e' : Z.det * W.det = D.m ^ n := by exact_mod_cast e
  have : |Z.det| ≤ |D.m| ^ n := by
    rw [← abs_pow]
    exact Int.le_of_dvd (abs_pos.2 (pow_ne_zero _ D.m0)) ((abs_dvd_abs _ _).2 ⟨_, e'.symm⟩)
  exact_mod_cast this

variable (D : IDat n a)

/-- Short spanning sets in good lattices. -/
theorem exists_short {K : ℝ} (hK : 1 ≤ K) : ∃ R : ℝ, 0 < R ∧ ∀ L F, D.Good L → D.Thick K L F →
    ∃ B : GQ n, im B L0 ≤ L ∧ ∀ j, F.q (mr (gm B) *ᵥ Pi.single j 1) ≤ R := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨R, hR, H⟩ := short_span n (ε := 1 / K)
    (C := n.factorial * (K + 1) ^ n * |(D.m : ℝ)| ^ n + 1) (by positivity)
  refine ⟨R, hR, fun L F hL hF => ?_⟩
  obtain ⟨P, hP⟩ := hL.basis
  have hdet : |(F.mul (fr P)).A.det| ≤ n.factorial * (K + 1) ^ n * |(D.m : ℝ)| ^ n + 1 := by
    have h1 := Fr.det_sq_le (F := F.mul (fr P)) (J := mr (gm (gram D P)))
      (Ji := mr (gi (gram D P))) (by rw [← mr_mul, gm_gi, mr_one]) hK0 fun x y => by
        rw [Fr.d_mul, Fr.d_mul]
        have e : bil (mr (gi (gram D P))) x y =
            bil (mr (gi D.J)) ((fr P).Bᵀ *ᵥ x) ((fr P).Bᵀ *ᵥ y) := by
          rw [← bil_mul, transpose_transpose,
            show gi (gram D P) = gi P * gi D.J * (gi P)ᵀ from rfl, mr_mul, mr_mul]; rfl
        rw [e]; exact hF.bndd _ _
    rw [det_mr] at h1
    have h2 : |((gm (gram D P)).det : ℝ)| ≤ |(D.m : ℝ)| ^ n := by
      exact_mod_cast abs_det_gram_le hL hP
    have h3 : (F.mul (fr P)).A.det ^ 2 ≤ n.factorial * (K + 1) ^ n * |(D.m : ℝ)| ^ n :=
      h1.trans (by gcongr)
    rw [← sq_abs] at h3
    nlinarith [abs_nonneg (F.mul (fr P)).A.det]
  obtain ⟨Z, hZ, hZR⟩ := H _ (F.mul (fr P)).det_ne hdet fun z hz => by
    change _ ≤ (F.mul (fr P)).q _
    rw [Fr.q_mul, ← qr_zq]
    change _ ≤ F.q (mr (gm P) *ᵥ _)
    rw [← qr_mulVec]
    have := hF.gap _ (hP ▸ mv_mem_im.2 (zq_mem z)) fun e => hz (by
      have e' : zq z = 0 := by rw [← gi_gm_v P (zq z), e, mulVec_zero]
      ext i; simpa using congrFun e' i)
    have := F.q_nonneg (qr (gm P *ᵥ zq z))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hZ' : (mz Z).det ≠ 0 := by rw [det_mz]; exact_mod_cast hZ
  refine ⟨P * ofDet (mz Z) hZ', ?_, fun j => ?_⟩
  · rw [im_mul, ← hP]
    refine im_le fun x hx => ?_
    rw [← gm_gi_v (ofDet (mz Z) hZ') x]
    exact maps_of_isI (M := mz Z) (fun i j => isI_int _) hx
  · have e : zr (fun i => Z i j) = mr (mz Z) *ᵥ Pi.single j 1 := by ext i; simp [zr]
    rw [gm_mul, gm_ofDet, mr_mul, ← mulVec_mulVec, ← e]
    exact (Fr.q_mul F (fr P) _).symm.trans_le (hZR j)



variable (D : IDat n a)

/-- The invariant of a lattice with a spanning set. -/
def inv (N : ℕ) (L : Lat n) (B : GQ n) : (Option (Fin a) → MQ n) × Set (Fin n → Fin N) :=
  (fun o => (gm B)ᵀ * D.fm o * gm B, res N (im B⁻¹ L))

variable {D}

/-- Equal invariants differ by an element of `U`. -/
theorem exists_of_inv_eq {N : ℕ} (hN : 0 < N) {R : ℝ} {L L' : Lat n} {F F' : Fr n}
    {B B' : GQ n} (hB : Short N R L F B)
    (hB' : Short N R L' F' B') (h : inv D N L B = inv D N L' B') :
    ∃ g ∈ D.U, gm g * gm B = gm B' ∧ im g L = L' := by
  simp only [inv, Prod.mk.injEq] at h
  obtain ⟨h1, h3⟩ := h
  have hres := eq_of_res_eq hN (le_im_inv hB.le)
    hB.den (le_im_inv hB'.le) hB'.den h3
  have main : ∀ {L L' : Lat n} {B B' : GQ n},
      (∀ o, (gm B)ᵀ * D.fm o * gm B = (gm B')ᵀ * D.fm o * gm B') →
      im B⁻¹ L = im B'⁻¹ L' →
      D.Ok (gm (B' * B⁻¹)) ∧ im (B' * B⁻¹) L = L' := by
    intro L L' B B' h1 h3
    set g := B' * B⁻¹
    have hg : gm g * gm B = gm B' := by rw [gm_mul, gm_inv, mul_assoc, gi_gm, mul_one]
    have him : im g L = L' := by rw [im_mul, h3, im_im_inv]
    have hfm : ∀ o, (gm g)ᵀ * D.fm o * gm g = D.fm o := fun o =>
      gram_cancel B (by rw [← gram_mul, hg, h1])
    have hJ : (gm g)ᵀ * D.Jm * gm g = D.Jm := hfm none
    have hcan : ∀ {M M' : MQ n}, (gm g)ᵀ * D.Jm * M = (gm g)ᵀ * D.Jm * M' → M = M' :=
      fun {M M'} e => by
        have := congrArg (fun X => gi D.J * (gi g)ᵀ * X) e
        simpa only [← mul_assoc, show gi D.J * (gi g)ᵀ * (gm g)ᵀ = gi D.J by
          rw [mul_assoc, ← transpose_mul, gm_gi, transpose_one, mul_one], gi_gm, one_mul]
          using this
    have hc : ∀ j, gm g * D.c j = D.c j * gm g := fun j => hcan (by
      have := hfm (some j)
      change (gm g)ᵀ * (D.Jm * D.c j) * gm g = D.Jm * D.c j at this
      rw [← mul_assoc, hJ, ← this]; simp only [mul_assoc])
    exact ⟨⟨hJ, hc⟩, him⟩
  obtain ⟨o1, o2⟩ := main (congrFun h1) hres
  obtain ⟨o3, -⟩ := main (fun o => (congrFun h1 o).symm) hres.symm
  have : B * B'⁻¹ = (B' * B⁻¹)⁻¹ := by simp
  rw [this] at o3
  exact ⟨_, ⟨o1, o3⟩, by rw [gm_mul, gm_inv, mul_assoc, gi_gm,
    mul_one], o2⟩

variable (D : IDat n a)

/-- **Finitely many classes.** Among the thick configurations with `P L`, finitely many
represent all, up to `U` and a bounded distortion. -/
theorem classes {K : ℝ} (hK : 1 ≤ K) (P : Lat n → Prop) : ∃ (C : ℝ) (T : Finset (Lat n)),
    0 ≤ C ∧ (∀ p ∈ T, P p) ∧ ∀ L F, P L → D.Good L → D.Thick K L F →
    ∃ g ∈ D.U, ∃ p ∈ T, im g p = L ∧ ∀ v, nsq v ≤ C * F.q (mr (gm g) *ᵥ v) ∧
      F.q (mr (gm g) *ᵥ v) ≤ C * nsq v := by
  classical
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨R, hR, HS⟩ := exists_short D hK
  have hR0 : 0 ≤ R := hR.le
  -- bounded Gram matrices
  let S : Set (MQ n) := {M | ∀ i j, BI (K * R * R) (M i j)}
  have hS : S.Finite := finite_mat (finite_BI _)
  have gramS : ∀ {L F B}, D.Good L → D.Thick K L F → im B L0 ≤ L →
      (∀ j, F.q (mr (gm B) *ᵥ Pi.single j 1) ≤ R) → ∀ o, (gm B)ᵀ * D.fm o * gm B ∈ S :=
    fun hL hF hB hc o i j => ⟨gram_int hL hB o i j, by
      rw [gram_apply]; exact bnd_q hK0 (hF.bnd o) (col_q hc i) (col_q hc j)⟩
  obtain ⟨C1, -, hC1⟩ := exists_common hS (fun M c => |(M.det : ℝ)| ≤ c)
    (fun _ _ _ h h' => h'.trans h) fun M _ => ⟨_, le_rfl⟩
  obtain ⟨M0, hM0⟩ := exists_nat_ge C1
  set N := M0.factorial with hNdef
  have hN : 0 < N := Nat.factorial_pos _
  -- lower comparison constant
  obtain ⟨C2, hC2, hC2'⟩ := exists_common hS (fun M c => ∀ (G : GQ n), gm G = M →
      ∀ (F : Fr n) (B : MR n), Bᵀ * mr D.Jm * B = mr (gm G) → Bnd K (mr D.Jm) F.q →
      (∀ j, F.q (B *ᵥ Pi.single j 1) ≤ R) → ∀ u, nsq u ≤ c * F.q (B *ᵥ u))
    (fun _ _ _ h h' G hG F B hB hb hc u => (h' G hG F B hB hb hc u).trans
      (mul_le_mul_of_nonneg_right h (F.q_nonneg _))) fun M _ => by
    by_cases hM : M.det = 0
    · exact ⟨0, fun G hG => absurd (hG ▸ hM) (det_gm G)⟩
    · obtain ⟨C, -, hC⟩ := le_q_of_cols (ofDet M hM)
      exact ⟨_, fun G hG F B hB hb hc u => hC F _ B K R hK0 hR0 (by rw [hB, hG]; rfl) hb hc u⟩
  -- configurations
  let Cfg := {x : Lat n × Fr n × GQ n // P x.1 ∧ D.Good x.1 ∧ D.Thick K x.1 x.2.1 ∧ Short N R x.1 x.2.1 x.2.2}
  have cfg : ∀ L F, P L → D.Good L → D.Thick K L F → ∃ x : Cfg, x.1.1 = L ∧ x.1.2.1 = F := by
    intro L F hP hL hF
    obtain ⟨B, hB, hc⟩ := HS L F hL hF
    refine ⟨⟨(L, F, B), hP, hL, hF, hB, hc, fun x hx => ?_⟩, rfl, rfl⟩
    have hint : ∀ i j, IsI (gm (gram D B) i j) := gram_int hL hB none
    obtain ⟨k, hk⟩ := dvd_fact (isI_det hint) (det_gm _) ((hC1 _ (gramS hL hF hB hc none)).trans hM0)
    have h1 : gm (gram D B) *ᵥ x ∈ L0 := by
      have : gm (gram D B) *ᵥ gi B *ᵥ gm B *ᵥ x ∈ L0 := gram_dual (dual_anti hB (hL.int hx))
      rwa [gi_gm_v] at this
    have h2 := maps_of_isI (M := ((k : ℚ) * (gm (gram D B)).det) • gi (gram D B))
      (fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
        exact (isI_int k).mul (isI_adj hint (gm_gi _) i j)) h1
    rwa [smul_mulVec, gi_gm_v, ← hk] at h2
  let I := fun x : Cfg => inv D N x.1.1 x.1.2.2
  have hI : (Set.range I).Finite := by
    refine ((finite_pi' hS).prod (Set.finite_univ (α := Set (Fin n → Fin N)))).subset ?_
    rintro _ ⟨⟨⟨L, F, B⟩, -, hL, hF, hB⟩, rfl⟩
    exact ⟨gramS hL hF hB.le hB.col, trivial⟩
  -- representatives
  have := hI.to_subtype
  have := Fintype.ofFinite (Set.range I)
  let rep : Set.range I → Cfg := fun i => i.2.choose
  have hrep : ∀ i, I (rep i) = i := fun i => i.2.choose_spec
  choose rad hrad0 hrad using fun i => Fr.exists_le (mr (gm (rep i).1.2.2))
  choose rad' hrad0' hrad' using fun i => Fr.exists_le (mr (gi (rep i).1.2.2))
  obtain ⟨r0, hr0⟩ := Finite.exists_le fun i => max (rad i) (rad' i)
  let r := max r0 0
  have hr : 0 ≤ r := le_max_right _ _
  let T : Finset (Lat n) := Finset.univ.image fun i => (rep i).1.1
  refine ⟨r * C2 + n * R * r, T, by positivity, fun p hp => ?_, fun L F hP hL hF => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact (rep i).2.1
  obtain ⟨⟨⟨L, F, B⟩, hP, hL, hF, hB⟩, rfl, rfl⟩ := cfg L F hP hL hF
  let i : Set.range I := ⟨_, ⟨⟨(L, F, B), hP, hL, hF, hB⟩, rfl⟩⟩
  have hi : ∀ u, nsq (mr (gm (rep i).1.2.2) *ᵥ u) ≤ r * nsq u := fun u => (hrad i u).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((hr0 i).trans (le_max_left _ _)))
      (nsq_nonneg _))
  have hj : ∀ u, nsq (mr (gi (rep i).1.2.2) *ᵥ u) ≤ r * nsq u := fun u => (hrad' i u).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((hr0 i).trans (le_max_left _ _)))
      (nsq_nonneg _))
  have hi' := hrep i
  change inv D N (rep i).1.1 (rep i).1.2.2 = inv D N L B at hi'
  have hmem : (rep i).1.1 ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  generalize rep i = y at hi hj hi' hmem
  obtain ⟨⟨L', F', B'⟩, hP', hL', hF', hB'⟩ := y
  obtain ⟨g, hg, hgB, hgL⟩ := exists_of_inv_eq hN hB' hB hi'
  refine ⟨g, hg, L', hmem, hgL, fun v => ?_⟩
  have e : mr (gm B) *ᵥ mr (gi B') *ᵥ v = mr (gm g) *ᵥ v := by
    rw [← hgB, mr_mul, ← mulVec_mulVec, mr_gm_gi]
  rw [← e]
  have h2 := hC2' _ (gramS hL hF hB.le hB.col none) (gram D B) rfl F _ (by
    rw [gram_eq, mr_mul, mr_mul, mr_t]) (hF.bnd none) hB.col (mr (gi B') *ᵥ v)
  have h3 := hi (mr (gi B') *ᵥ v)
  rw [mr_gm_gi] at h3
  have h4 := q_le_of_cols F _ hB.col (mr (gi B') *ᵥ v)
  have q0 := F.q_nonneg (mr (gm B) *ᵥ mr (gi B') *ᵥ v)
  have n0 := nsq_nonneg v
  constructor
  · calc _ ≤ r * nsq (mr (gi B') *ᵥ v) := h3
      _ ≤ r * (C2 * F.q (mr (gm B) *ᵥ mr (gi B') *ᵥ v)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ n * R * nsq (mr (gi B') *ᵥ v) := h4
      _ ≤ n * R * (r * nsq v) := by gcongr; exact hj v
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left (by positivity)

end

end ReductionTheory.IC
