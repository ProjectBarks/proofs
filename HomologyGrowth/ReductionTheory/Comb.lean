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

public import HomologyGrowth.ReductionTheory.Cob3
public import HomologyGrowth.ReductionTheory.Model

@[expose] public section

/-!
# The group of the uniform model carries a combing
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open Matrix

noncomputable section

variable {n a b : ℕ}

theorem pt_one : (pt (1 : GQ n)).1 = L0 := im_one _

theorem q_pt_one (v : VR n) : (pt (1 : GQ n)).2.q v = nsq v := by
  rw [q_pt, gi_one, mr_one, one_mulVec]

theorem finite_ball (k : ℝ) : {z : Fin n → ℤ | nsq (zr z) ≤ k}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_ge k
  refine (finite_pi' (Set.finite_Icc (-(M : ℤ)) M)).subset fun z hz i => ?_
  have h1 : ((z i ^ 2 : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by
    push_cast; exact ((sq_le_nsq (zr z) i).trans hz).trans hM
  have h2 : z i ^ 2 ≤ M := by exact_mod_cast h1
  constructor <;> nlinarith

namespace Dat
variable (D : Dat n a b)

theorem exists_K : ∃ K : ℝ, 1 ≤ K ∧ (∀ o, Bnd K (mr (D.fm o)) nsq) ∧ Bnd K (mr (gi D.J)) nsq ∧
    ∀ l, 2 * nsq (qr (D.w l)) ≤ K := by
  obtain ⟨K1, h1, H1⟩ := exists_common (Set.finite_univ (α := Option (Fin a)))
    (fun o c => Bnd c (mr (D.fm o)) nsq) (fun _ _ _ h h' => h'.mono h nsq_nonneg)
    fun o _ => (Fr.exists_bnd _).imp fun _ h => h.2
  obtain ⟨K2, h2, H2⟩ := Fr.exists_bnd (mr (gi D.J))
  obtain ⟨K3, h3, H3⟩ := exists_common (Set.finite_univ (α := Fin b))
    (fun l c => 2 * nsq (qr (D.w l)) ≤ c) (fun _ _ _ h h' => h'.trans h) fun _ _ => ⟨_, le_rfl⟩
  refine ⟨K1 + K2 + K3, by linarith, fun o => (H1 o trivial).mono (by linarith) nsq_nonneg,
    H2.mono (by linarith) nsq_nonneg, fun l => (H3 l trivial).trans (by linarith)⟩

variable {D}

theorem Ok.bnd {g : GQ n} (h : D.Ok (gi g)) {K : ℝ} (o : Option (Fin a))
    (H : Bnd K (mr (D.fm o)) nsq) : Bnd K (mr (D.fm o)) (fr g⁻¹).q := fun x y => by
  rw [← h.fm o, mr_mul, mr_mul, mr_t, bil_mul]; exact H _ _

theorem Ok.bndd {g : GQ n} (h : D.Ok (gm g)) {K : ℝ}
    (H : Bnd K (mr (gi D.J)) nsq) : Bnd K (mr (gi D.J)) (fr g⁻¹).d := fun x y => by
  have e : gm g * gi D.J * (gm g)ᵀ = gi D.J := by
    have : (gm g * gi D.J * (gm g)ᵀ) * D.Jm = 1 := by
      calc _ = gm g * gi D.J * ((gm g)ᵀ * D.Jm * gm g) * gi g := by
            simp only [mul_assoc, gm_gi, mul_one]
        _ = 1 := by rw [h.isom, mul_assoc (gm g), gi_gm, mul_one, gm_gi]
    rw [← mul_one (gm g * gi D.J * (gm g)ᵀ), ← gm_gi D.J, ← mul_assoc, this, one_mul]
  have := H ((mr (gm g))ᵀ *ᵥ x) ((mr (gm g))ᵀ *ᵥ y)
  rwa [← bil_mul, transpose_transpose, ← mr_t, ← mr_mul, ← mr_mul, e] at this

theorem q_pt_w (g : D.Δ) (l : Fin b) : (fr g.1⁻¹).q (qr (D.w l)) = nsq (qr (D.w l)) := by
  change nsq (mr (gi g.1) *ᵥ _) = _
  rw [← qr_mulVec, (oki g).fix]

variable (D)

def eig (g : D.Δ) : Eig (fr g.1⁻¹) := (exists_eig _).some

def cl (t : ℕ) (g : D.Δ) : Lat n × Fr n := (D.clamp t (im g.1 L0), (D.eig g).cl t)

theorem st_pt (g : D.Δ) : D.St (pt g.1).1 := (D.good0.im g).st

theorem finite_near (r : ℕ) : {g : D.Δ | D.Near r (pt 1) (pt g.1)}.Finite := by
  obtain ⟨C, hC, hC'⟩ := Fr.exists_le (mr (gm (D.s ^ r)))
  let f : D.Δ → Fin n → VQ n := fun g j => D.sh r (gm g.1 *ᵥ Pi.single j 1)
  have hf : Function.Injective f := fun g h e => by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    have := congrArg (fun v => gi (D.s ^ r) *ᵥ v) (congrFun e j)
    simp only [f, sh, gi_gm_v, col_eq] at this
    exact congrFun this i
  refine Set.Finite.of_finite_image (f := f) ((finite_pi' ((finite_ball (C * 4 ^ r)).image
    zq)).subset ?_) hf.injOn
  rintro _ ⟨g, hg, rfl⟩ j
  have h1 : gm g.1 *ᵥ Pi.single j 1 ∈ im g.1 L0 := mv_mem_im.2 (single_mem j)
  have h2 : f g j ∈ L0 := pt_one (n := n) ▸ hg.2.1 _ h1
  obtain ⟨z, hz⟩ := exists_zq h2
  refine ⟨z, ?_, hz⟩
  change nsq (zr z) ≤ _
  have h3 := hg.2.2.2.2.1 (qr (gm g.1 *ᵥ Pi.single j 1))
  rw [q_pt_one, q_pt, ← qr_mulVec, gi_gm_v, qr_single, nsq_single, mul_one] at h3
  rw [← qr_zq, hz]
  change nsq (qr (gm (D.s ^ r) *ᵥ _)) ≤ _
  rw [qr_mulVec]
  exact (hC' _).trans (by gcongr)

theorem combed : Combed D.Δ := by
  obtain ⟨K, hK, H1, H2, H3⟩ := D.exists_K
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨r, hr⟩ := D.cob (K := n ^ 2 * K + K) (by nlinarith [sq_nonneg (n : ℝ)])
  let X := {x : Lat n × Fr n // D.St x.1}
  let P : D.Δ → X := fun g => ⟨pt g.1, D.st_pt g⟩
  let Q : ℕ → D.Δ → X := fun t g => ⟨D.cl t g, ((D.good0.im g).good_clamp t).st⟩
  have refl : ∀ x : X, D.Near 0 x.1 x.1 := fun x =>
    ⟨Le.of_le le_rfl, Le.of_le le_rfl, x.2, x.2, fun v => by simp, fun v => by simp⟩
  have hact : ∀ g h : D.Δ, D.Near 0 (act g.1 (pt h.1)) (pt (g * h).1) := fun g h =>
    near_act_pt g.1 h.1 (D.st_pt (g * h))
  refine Model.combed (X := X)
    { near := fun r x y => D.Near r x.1 y.1
      pt := P
      cl := Q
      mono := Near.mono
      refl := refl
      symm := Near.symm
      trans := Near.trans
      inv := fun g h k H => by
        have := ((hact g h).symm.trans (H.act g)).trans (hact g k)
        rwa [zero_add, add_zero] at this
      fin := D.finite_near
      exh := fun g => exists_near _ _ (D.good0.im 1) (D.good0.im g)
      base := ⟨0, fun g => ?_⟩
      stop := fun g => ?_
      lip := fun r => ⟨r + 1, fun t g h H => ?_⟩
      step := ⟨1, fun t g => ?_⟩
      cob := ⟨r, fun t g => hr _ _ ((D.good0.im g).good_clamp t) ?_⟩ }
  · have e : D.clamp 0 (im g.1 L0) = (pt (1 : GQ n)).1 := by rw [clamp_zero, pt_one]
    refine ⟨Le.of_le e.le, Le.of_le e.ge, (Q 0 g).2, (P 1).2, fun v => ?_, fun v => ?_⟩ <;>
      simp [Q, P, cl, Eig.q_cl_zero, q_pt_one]
  · obtain ⟨k, k1, k2⟩ := (D.good0.im g).comm
    obtain ⟨t, ht⟩ := (D.eig g).cl_stop
    refine ⟨max k t, fun t' h => Subtype.ext (Prod.ext ?_ (ht t' (le_of_max_le_right h)))⟩
    exact clamp_eq ((D.up_anti (le_of_max_le_left h)).trans k1)
      (k2.trans (D.dn_mono (le_of_max_le_left h)))
  · have hc : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
    refine near_of (c := 3 * 4 ^ r) ((clamp_lip H.1 t).mono (Q t h).2 (Nat.le_succ r))
      ((clamp_lip H.2.1 t).mono (Q t g).2 (Nat.le_succ r)) (Q t g).2 (Q t h).2
      (by rw [pow_succ']; gcongr; norm_num)
      ((D.eig g).q_cl_lip (D.eig h) hc H.2.2.2.2.1 t)
      ((D.eig h).q_cl_lip (D.eig g) hc H.2.2.2.2.2 t)

  · exact ⟨((D.good0.im g).clamp_step t).1, ((D.good0.im g).clamp_step t).2, (Q t g).2,
      (Q (t + 1) g).2, fun v => by rw [pow_one]; exact ((D.eig g).q_cl_step t v).2,
      fun v => by rw [pow_one]; exact ((D.eig g).q_cl_step t v).1⟩
  · refine ⟨fun o => ((D.eig g).bnd_cl hK0 (H1 o) ((oki g).bnd o (H1 o)) t).mono
      (by linarith) (Fr.q_nonneg _), ((D.eig g).bnd_cl_d hK0 H2 ((ok g).bndd H2) t).mono
      (by linarith) (Fr.d_nonneg _), fun l => ?_⟩
    have := (D.eig g).q_cl_le t (qr (D.w l))
    rw [q_pt_w] at this
    have := H3 l
    have : 0 ≤ (n : ℝ) ^ 2 * K := by positivity
    change ((D.eig g).cl t).q _ ≤ _
    linarith

end Dat

end

end ReductionTheory
