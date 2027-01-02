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

public import HomologyGrowth.ReductionTheory.Cob2

@[expose] public section

/-!
# Coboundedness: the main statement
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open Matrix

noncomputable section

variable {n a b : ℕ}

/-- Closeness of points of the model space. -/
def Dat.Near (D : Dat n a b) (r : ℕ) (x y : Lat n × Fr n) : Prop :=
  D.Le r x.1 y.1 ∧ D.Le r y.1 x.1 ∧ D.St x.1 ∧ D.St y.1 ∧
    (∀ v, x.2.q v ≤ 4 ^ r * y.2.q v) ∧ ∀ v, y.2.q v ≤ 4 ^ r * x.2.q v

/-- The point attached to `g`. -/
def pt (g : GQ n) : Lat n × Fr n := (im g L0, fr g⁻¹)

theorem q_pt (g : GQ n) (v : VR n) : (pt g).2.q v = nsq (mr (gi g) *ᵥ v) := rfl

theorem mr_gm_gi (g : GQ n) (v : VR n) : mr (gm g) *ᵥ mr (gi g) *ᵥ v = v := (fr g).A_B v
theorem mr_gi_gm (g : GQ n) (v : VR n) : mr (gi g) *ᵥ mr (gm g) *ᵥ v = v := (fr g).B_A v

namespace Dat
variable {D : Dat n a b}

theorem cmp_mono {c c' : ℝ} (h : c ≤ c') {F G : Fr n} (H : ∀ v, F.q v ≤ c * G.q v) (v : VR n) :
    F.q v ≤ c' * G.q v := (H v).trans (mul_le_mul_of_nonneg_right h (G.q_nonneg v))

theorem Near.mono {r s : ℕ} {x y : Lat n × Fr n} (h : r ≤ s) (H : D.Near r x y) :
    D.Near s x y :=
  have h4 : (4 : ℝ) ^ r ≤ 4 ^ s := pow_le_pow_right₀ (by norm_num) h
  ⟨H.1.mono H.2.2.2.1 h, H.2.1.mono H.2.2.1 h, H.2.2.1, H.2.2.2.1, cmp_mono h4 H.2.2.2.2.1,
    cmp_mono h4 H.2.2.2.2.2⟩

theorem Near.symm {r : ℕ} {x y : Lat n × Fr n} (H : D.Near r x y) : D.Near r y x :=
  ⟨H.2.1, H.1, H.2.2.2.1, H.2.2.1, H.2.2.2.2.2, H.2.2.2.2.1⟩

theorem Near.trans {r s : ℕ} {x y z : Lat n × Fr n} (H : D.Near r x y) (H' : D.Near s y z) :
    D.Near (r + s) x z := by
  refine ⟨add_comm s r ▸ H.1.trans H'.1, H'.2.1.trans H.2.1, H.2.2.1, H'.2.2.2.1,
    fun v => ?_, fun v => ?_⟩
  · rw [pow_add, mul_assoc]; exact (H.2.2.2.2.1 v).trans (by gcongr; exact H'.2.2.2.2.1 v)
  · rw [pow_add, mul_comm ((4 : ℝ) ^ r), mul_assoc]
    exact (H'.2.2.2.2.2 v).trans (by gcongr; exact H.2.2.2.2.2 v)

theorem near_of {r : ℕ} {c : ℝ} {x y : Lat n × Fr n} (h1 : D.Le r x.1 y.1) (h2 : D.Le r y.1 x.1)
    (s1 : D.St x.1) (s2 : D.St y.1) (hc : c ≤ 4 ^ r) (q1 : ∀ v, x.2.q v ≤ c * y.2.q v)
    (q2 : ∀ v, y.2.q v ≤ c * x.2.q v) : D.Near r x y :=
  ⟨h1, h2, s1, s2, cmp_mono hc q1, cmp_mono hc q2⟩

theorem exists_pow4 (c : ℝ) (k : ℕ) : ∃ r, k ≤ r ∧ c ≤ 4 ^ r := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 4)
  exact ⟨max k r, le_max_left _ _, hr.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))⟩

theorem exists_near {L L' : Lat n} (F F' : Fr n) (h : D.Good L) (h' : D.Good L') :
    ∃ r, D.Near r (L, F) (L', F') := by
  obtain ⟨k, k1, k2⟩ := h.comm
  obtain ⟨l, l1, l2⟩ := h'.comm
  obtain ⟨c, -, c1⟩ := F.exists_cmp F'
  obtain ⟨d, -, d1⟩ := F'.exists_cmp F
  obtain ⟨r, hr, hc⟩ := exists_pow4 (max c d) (k + l)
  refine ⟨r, near_of ?_ ?_ h.st h'.st hc (cmp_mono (le_max_left _ _) c1)
    (cmp_mono (le_max_right _ _) d1)⟩
  · exact ((show D.Le k L L0 from fun _ h => k2 h).trans (D.le_up.1 l1)).mono h'.st (by omega)
  · exact ((show D.Le l L' L0 from fun _ h => l2 h).trans (D.le_up.1 k1)).mono h.st hr

/-- The action on points. -/
def act (g : GQ n) (x : Lat n × Fr n) : Lat n × Fr n := (im g x.1, x.2.mul (fr g⁻¹))

theorem q_act (g : GQ n) (x : Lat n × Fr n) (v : VR n) :
    (act g x).2.q v = x.2.q (mr (gi g) *ᵥ v) := Fr.q_mul _ _ _

theorem Near.act {r : ℕ} (g : D.Δ) {x y : Lat n × Fr n} (H : D.Near r x y) :
    D.Near r (act g.1 x) (act g.1 y) :=
  ⟨(le_im g).2 H.1, (le_im g).2 H.2.1, (le_im g).2 H.2.2.1, (le_im g).2 H.2.2.2.1,
    fun v => by rw [q_act, q_act]; exact H.2.2.2.2.1 _,
    fun v => by rw [q_act, q_act]; exact H.2.2.2.2.2 _⟩

theorem near_act_pt (g h : GQ n) (hs : D.St (im (g * h) L0)) : D.Near 0 (act g (pt h)) (pt (g * h)) := by
  have e : (act g (pt h)).1 = (pt (g * h)).1 := (im_mul _ _ _).symm
  have e' : ∀ v, (act g (pt h)).2.q v = (pt (g * h)).2.q v := fun v => by
    rw [q_act, q_pt, q_pt, gi_mul, mr_mul, mulVec_mulVec]
  refine ⟨Le.of_le e.le, Le.of_le e.ge, e ▸ hs, hs, fun v => ?_, fun v => ?_⟩ <;> simp [e']

variable (D)

/-- **Coboundedness.** -/
theorem cob {K : ℝ} (hK : 1 ≤ K) : ∃ r, ∀ L F, D.Good L → D.GoodF K F →
    ∃ g : D.Δ, D.Near r (L, F) (pt g.1) := by
  classical
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨R, hR, HS⟩ := D.exists_short hK
  have hR0 : 0 ≤ R := hR.le
  -- bounded Gram matrices
  let S : Set (MQ n) := {M | ∀ i j, BI (K * R * R) (M i j)}
  have hS : S.Finite := finite_mat (finite_BI _)
  have gramS : ∀ {L F B}, D.Good L → D.GoodF K F → im B L0 ≤ L →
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
  let Cfg := {x : Lat n × Fr n × GQ n // D.Good x.1 ∧ D.GoodF K x.2.1 ∧ Short N R x.1 x.2.1 x.2.2}
  have cfg : ∀ L F, D.Good L → D.GoodF K F → ∃ x : Cfg, x.1.1 = L ∧ x.1.2.1 = F := by
    intro L F hL hF
    obtain ⟨B, hB, hc⟩ := HS L F hL hF
    refine ⟨⟨(L, F, B), hL, hF, hB, hc, fun x hx => ?_⟩, rfl, rfl⟩
    have hint : ∀ i j, IsI (gm (D.gram B) i j) := gram_int hL hB none
    obtain ⟨k, hk⟩ := dvd_fact (isI_det hint) (det_gm _) ((hC1 _ (gramS hL hF hB hc none)).trans hM0)
    have h1 : gm (D.gram B) *ᵥ x ∈ L0 := by
      have : gm (D.gram B) *ᵥ gi B *ᵥ gm B *ᵥ x ∈ L0 := gram_dual (dual_anti hB (hL.int hx))
      rwa [gi_gm_v] at this
    have h2 := maps_of_isI (M := ((k : ℚ) * (gm (D.gram B)).det) • gi (D.gram B))
      (fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
        exact (isI_int k).mul (isI_adj hint (gm_gi _) i j)) h1
    rwa [smul_mulVec, gi_gm_v, ← hk] at h2
  let I := fun x : Cfg => D.inv N x.1.1 x.1.2.2
  have hI : (Set.range I).Finite := by
    refine ((finite_pi' hS).prod ((finite_pi' (finite_pi' (finite_BI (K * R * K)))).prod
      (Set.finite_univ (α := Set (Fin n → Fin N))))).subset ?_
    rintro _ ⟨⟨⟨L, F, B⟩, hL, hF, hB⟩, rfl⟩
    refine ⟨gramS hL hF hB.le hB.col, fun l i => ?_, trivial⟩
    change BI _ (((gm B)ᵀ *ᵥ D.Jm *ᵥ D.w l) i)
    rw [col_apply, ← bil]
    exact ⟨hL.bilI (col_mem hB.le i) (hL.wmem l), bnd_q hK0 (hF.bnd none) (col_q hB.col i) (hF.w l)⟩
  -- representatives
  have := hI.to_subtype
  let rep : Set.range I → Cfg := fun i => i.2.choose
  have hrep : ∀ i, I (rep i) = i := fun i => i.2.choose_spec
  choose rad hrad using fun i => exists_near (rep i).1.2.1 (pt (1 : GQ n)).2 (rep i).2.1 D.good0
  obtain ⟨r0, hr0⟩ := Finite.exists_le rad
  set C3 := (n * R + 1) * C2
  obtain ⟨r1, -, hr1⟩ := exists_pow4 C3 0
  refine ⟨r1 + r0, fun L F hL hF => ?_⟩
  obtain ⟨⟨⟨L, F, B⟩, hL, hF, hB⟩, rfl, rfl⟩ := cfg L F hL hF

  let i : Set.range I := ⟨_, ⟨⟨(L, F, B), hL, hF, hB⟩, rfl⟩⟩
  have hi := hrad i
  have hi' := hrep i
  change D.Near _ ((rep i).1.1, (rep i).1.2.1) (L0, _) at hi
  change D.inv N (rep i).1.1 (rep i).1.2.2 = D.inv N L B at hi'
  generalize rep i = y at hi hi'
  obtain ⟨⟨L', F', B'⟩, hL', hF', hB'⟩ := y
  obtain ⟨g, hg, hgL⟩ := exists_of_inv_eq hN hL' hL hB' hB hi'
  have cmp : ∀ {L F B L' F' B'}, D.GoodF K F' → Short N R L F B → D.Good L' →
      Short N R L' F' B' → ∀ u, F.q (mr (gm B) *ᵥ u) ≤ C3 * F'.q (mr (gm B') *ᵥ u) := by
    intro L F B L' F' B' hF' hB hL' hB' u
    have h1 := q_le_of_cols F _ hB.col u
    have h2 := hC2' _ (gramS hL' hF' hB'.le hB'.col none) (D.gram B') rfl F' _ (by
      rw [gram_eq, mr_mul, mr_mul, mr_t]) (hF'.bnd none) hB'.col u
    have := nsq_nonneg u
    calc _ ≤ (n * R + 1) * nsq u := by linarith
      _ ≤ (n * R + 1) * (C2 * F'.q (mr (gm B') *ᵥ u)) := by gcongr
      _ = _ := by rw [mul_assoc]
  have eu : ∀ u, mr (gi g.1) *ᵥ mr (gm B) *ᵥ u = mr (gm B') *ᵥ u := fun u => by
    rw [← hg, mr_mul, ← mulVec_mulVec, mr_gi_gm]
  have hnear : D.Near r1 (L, F) (act g.1 (L', F')) := by
    refine near_of (Le.mono (Le.of_le hgL.ge) ((le_im g).2 hL'.st) (Nat.zero_le _))
      (Le.mono (Le.of_le hgL.le) hL.st (Nat.zero_le _)) hL.st ((le_im g).2 hL'.st) hr1
      (fun v => ?_) (fun v => ?_)
    · rw [q_act, ← mr_gm_gi B v, eu]; exact cmp hF' hB hL' hB' _
    · rw [q_act, ← mr_gm_gi B v, eu]; exact cmp hF hB' hL hB _
  have hi2 : D.Near r0 (L', F') (pt 1) := by
    have : pt (1 : GQ n) = (L0, (pt (1 : GQ n)).2) := by rw [pt, im_one]
    rw [this]; exact hi.mono (hr0 i)
  refine ⟨g, hnear.trans ?_⟩
  have := (hi2.act g).trans (near_act_pt g.1 1 (D.good0.im (g * 1)).st)
  simpa using this

end Dat

end

end ReductionTheory
