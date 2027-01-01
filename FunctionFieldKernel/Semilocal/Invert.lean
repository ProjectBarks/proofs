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

public import FunctionFieldKernel.Semilocal.Supp
public import FunctionFieldKernel.Semilocal.Inv

/-!
# Squares and inversion modulo `N`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal.Cr

open KernelCore Filter Topology
open KernelCore.Algebra (Q sc coord ofCoord qinv emb Bd)
open KernelCore.Approx (pure bil sqn Ctx nv)
open KernelCore.Approx.Ctx (At)
open Semilocal Semilocal.Env

noncomputable section

/-! ### Group theory -/

section Grp
variable {G : Type} [Group G] {M : Subgroup G} [M.Normal]

theorem cenM_iff {x u : G} : u ∈ cenM M x ↔ Commute (u : G ⧸ M) (x : G ⧸ M) := by
  rw [mem_cenM, ← QuotientGroup.eq_one_iff, ← commutatorElement_eq_one_iff_commute,
    commutatorElement_def]
  simp

theorem cenM_of_comm {x u : G} (h : u * x = x * u) : u ∈ cenM M x :=
  cenM_iff.2 (Commute.map (show Commute u x from h) (QuotientGroup.mk' M))

theorem cenM_sq {u w c g : G} (h : u ∈ cenM M w) (hc : c * u = u * c) (hg : w * w = g * c) :
    u ∈ cenM M g := by
  rw [eq_mul_inv_of_mul_eq hg.symm, cenM_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact ((cenM_iff.1 h).mul_right (cenM_iff.1 h)).mul_right
    (cenM_iff.1 (cenM_of_comm hc.symm)).inv_right

theorem inv_of_cenM {u c q f : G} (hu : u ∈ cenM M f) (hq : q ∈ cenM M f)
    (hc : c * f = f⁻¹ * c) : u⁻¹ * c * q⁻¹ * f * (u⁻¹ * c * q⁻¹)⁻¹ * f ∈ M := by
  rw [← QuotientGroup.eq_one_iff]
  have h1 := (cenM_iff.1 hu).inv_left.inv_right
  have h2 := (cenM_iff.1 hq).inv_left
  have h3 : (c : G ⧸ M) * f = (f : G ⧸ M)⁻¹ * c := by
    simpa using congrArg (QuotientGroup.mk' M) hc
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  have : (u : G ⧸ M)⁻¹ * c * (q : G ⧸ M)⁻¹ * f = (f : G ⧸ M)⁻¹ * ((u : G ⧸ M)⁻¹ * c * (q : G ⧸ M)⁻¹) := by
    rw [mul_assoc _ _ (f : G ⧸ M), h2.eq, ← mul_assoc, mul_assoc _ (c : G ⧸ M), h3,
      ← mul_assoc, h1.eq]
    simp only [mul_assoc]
  rw [this]; group

theorem inv_congr {g f w : G} (hw : w ∈ M) (h : g * (f * w) * g⁻¹ * (f * w) ∈ M) :
    g * f * g⁻¹ * f ∈ M := by
  rw [← QuotientGroup.eq_one_iff] at h ⊢
  simpa [(QuotientGroup.eq_one_iff w).2 hw] using h

end Grp

/-! ### Algebra -/

section Alg
variable {F : Type} [Field F] [NeZero (2 : F)] {a b : F}

theorem star_mul_of_hf {c g : Q F a b} (h : c * hf g = star (hf g) * c) :
    c * g = star g * c := by
  have h2 : (1 + 1 : F) ≠ 0 := two_ne1
  have e : star (hf g) = (1 + 1 : F)⁻¹ • (1 + star g) := by
    ext <;> simp [hf]
  rw [e, hf, mul_smul_comm, smul_mul_assoc] at h
  have := smul_right_injective _ (inv_ne_zero h2) h
  simpa [mul_add, add_mul] using this

end Alg

variable {k : Type} [Field k] [FFld k] [RatF k] {E : Env k}

/-! ### The scalar `w * star w` -/

/-- The norm of `w` as a scalar unit. -/
def scU (w : E.U) : E.U := w * st w

theorem val_scU (w : E.U) : (scU w : E.D) = sc (nrd (w : E.D)) := by
  rw [scU, Units.val_mul, val_st, KernelCore.Algebra.mul_star_self]

theorem scU_comm (w u : E.U) : scU w * u = u * scU w :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, val_scU, KernelCore.Algebra.sc_mul,
    KernelCore.Algebra.mul_sc])

theorem scU_mem_H {r : ℕ} {w : E.U} (hw : w ∈ E.H r) : scU w ∈ E.H r :=
  (E.H r).mul_mem hw (star_mem_H hw)

theorem sq_eq_sqU (w : E.U) : w * w = sqU (w : E.D) * scU w := by
  rw [sqU_eq_st, scU, show w * st w = st w * w from Units.ext (by
    rw [Units.val_mul, Units.val_mul, val_st, KernelCore.Algebra.mul_star_self,
      KernelCore.Algebra.star_mul_self'])]
  group

theorem conj_inv_of_star {c f : E.U} (hf : f ∈ E.S)
    (h : (c : E.D) * f = star (f : E.D) * c) : c * f = f⁻¹ * c :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, star_eq_inv hf, h])

/-! ### Hypotheses on `N` -/

variable (E) in
/-- The hypotheses of `SemiCore` on `N`. -/
structure Hyp (N : Subgroup E.U) (r : ℕ) : Prop where
  le : N ≤ E.S
  norm : ∀ g ∈ E.S, ∀ n ∈ N, g * n * g⁻¹ ∈ N
  fin : N.relIndex E.S ≠ 0
  dense : ∀ g ∈ E.F r, ∀ e : ℕ, ∃ n ∈ N, n⁻¹ * g ∈ E.F e

namespace Hyp
variable {N : Subgroup E.U} {r : ℕ}

theorem pos (hN : Hyp E N r) : 0 < N.relIndex E.S := Nat.pos_of_ne_zero hN.fin

theorem pw_le (hN : Hyp E N r) : pw E (N.relIndex E.S) ≤ N := by
  have : (N.subgroupOf E.S).Normal := ⟨fun n hn g => hN.norm g g.2 n hn⟩
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (N.subgroupOf E.S).pow_index_mem ⟨g, hg⟩

/-- `H r` normalizes `N`. -/
theorem conj_mem (hN : Hyp E N r) {h n : E.U} (hh : h ∈ E.H r) (hn : n ∈ N) :
    h * n * h⁻¹ ∈ N := by
  obtain ⟨u, hu, hf⟩ := exists_cenM hN.pos n hh
  have h1 : u * n * u⁻¹ ∈ N := by simpa using mul_mem (hN.pw_le hu) hn
  have := hN.norm _ hf.2 _ h1
  rwa [show h * u⁻¹ * (u * n * u⁻¹) * (h * u⁻¹)⁻¹ = h * n * h⁻¹ by group] at this

/-- A representative of `z N` in the coset `g F s`. -/
theorem exists_rep (hN : Hyp E N r) {z g : E.U} (hF : z ∈ E.F r) (hg : g ∈ E.F r) (s : ℕ) :
    ∃ w ∈ N, ∃ x ∈ E.F s, z * w = g * x := by
  obtain ⟨w, hw, hx⟩ := hN.dense _ ((E.F r).mul_mem ((E.F r).inv_mem hF) hg) s
  exact ⟨w, hw, _, (E.F s).inv_mem hx, by group⟩

/-- **Squares.** Every coset of `N` in `F r` contains `sqn x` for some `x ∈ H r`. -/
theorem exists_sqU (hN : Hyp E N r) {z : E.U} (hF : z ∈ E.F r) :
    ∃ x ∈ E.H r, ∃ w ∈ N, z * w = sqU (x : E.D) := by
  have key : ∃ w ∈ N, z * w ∈ E.S ∧ nrd (hf ((z * w : E.U) : E.D)) ≠ 0 ∧
      E.Sm r (hf ((z * w : E.U) : E.D) - 1) := by
    rcases E.V.eq_empty_or_nonempty with hV | ⟨v0, hv0⟩
    · obtain ⟨w, hwF, hw, hd, -⟩ := exists_field (wit_pw hN.pos r) z ∅ (by simp) ∅ (by simp)
      refine ⟨w, hN.pw_le hw, mul_mem hF.2 hwF.2, ?_, fun v hv => by simp [hV] at hv⟩
      rw [hf, KernelCore.Algebra.nrd_smul]
      refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne1)) (nrd_one_add_ne fun h => hd ?_)
      change bil _ _ ≠ 0 at hd
      change bil _ _ = 0
      rw [← bil_pure_left, h]; simp [bil]
    · obtain ⟨s, hs⟩ := exists_coset (E := E) 1
        (fun v y => Bd (E.rad r v) (hf y - 1)) fun v _ =>
          ev_near (p := hf) (rad_pos r v)
            (ContinuousAt.smul (f := fun _ => (1 + 1 : Kv v)⁻¹) (g := fun z : E.X.Dv v => 1 + z)
              continuousAt_const (continuousAt_const.add continuousAt_id))
            (by rw [Units.val_one, map_one, hf_one, sub_self]
                exact KernelCore.Algebra.bd_zero (rad_pos r v).le)
      obtain ⟨w, hw, x, hx, e⟩ := hN.exists_rep hF (one_mem _) s
      have hsm : E.Sm r (hf ((z * w : E.U) : E.D) - 1) := sm_of fun v hv => by
        rw [map_hf, e]; exact hs x hx v hv
      exact ⟨w, hw, mul_mem hF.2 (hN.le hw), Sm.nrd_ne' hv0 hsm, hsm⟩
  obtain ⟨w, hw, hS, h0, hsm⟩ := key
  exact ⟨_, toU_mem_H h0 hsm, w, hw, (sqU_hf hS h0).symm⟩

end Hyp

/-! ### Inversion -/

/-- From an inverter `u * T` with `u` centralizing `f` modulo powers and `T ∈ H r`. -/
theorem exists_inv_of {r m : ℕ} (hm : 0 < m) {u T f : E.U} (hu : u ∈ cenM (pw E m) f)
    (hT : T ∈ E.H r) (hc : u * T * f = f⁻¹ * (u * T)) :
    ∃ g ∈ E.F r, g * f * g⁻¹ * f ∈ pw E m := by
  obtain ⟨q, hq, hg⟩ := exists_cenM hm f hT
  exact ⟨_, hg, by simpa using inv_of_cenM hu hq hc⟩

theorem exists_inv_of_ok {r m : ℕ} (hm : 0 < m) {v0 : Place k} (hv0 : v0 ∈ E.V) {n g : E.U}
    (hn : n ∈ pw E m) (hd : bil (n : E.D) n ≠ 0) (hg : g ∈ E.S)
    (h : ∀ v ∈ E.V, Ok (qmap (emb v) (n : E.D)) (hf (qmap (emb v) (g : E.D))) (E.rad r v)
      (qmap (emb v) (g : E.D))) :
    ∃ c ∈ E.F r, c * g * c⁻¹ * g ∈ pw E m := by
  have h2' : nrd (ax (n : E.D) (hf (g : E.D))) ≠ 0 := fun h0 => (h v0 hv0).2.1 (by
    rw [ax, ← map_hf, ← map_mul, ← Semilocal.map_pure, nrd_qmap, ← ax, h0, map_zero])
  simp only [Ok, ax, ← map_hf, ← map_dd, ← map_tt, ← map_mul, map_bil,
    ne_eq, map_eq_zero] at h
  obtain ⟨-, -, h3, -⟩ := h v0 hv0
  set w := hf (g : E.D)
  have s4 : E.Sm r (w - 1) := sm_of fun v hv => (h v hv).2.2.2.1
  have s5 : E.Sm r (dd (n : E.D) w - 1) := sm_of fun v hv => (h v hv).2.2.2.2.1
  have s6 : E.Sm r (tt (n : E.D) w w - 1) := sm_of fun v hv => (h v hv).2.2.2.2.2
  have nw := Sm.nrd_ne' hv0 s4
  have n5 := Sm.nrd_ne' hv0 s5
  have n6 := Sm.nrd_ne' hv0 s6
  have ne : nrd (pure (n : E.D)) ≠ 0 := by
    rw [KernelCore.Approx.nrd_of_re (KernelCore.Approx.pure_re _)]; exact neg_ne_zero.2 hd
  set W := toU w
  set u := toU (pure (n : E.D)) * toU (dd (n : E.D) w)
  set T := toU (tt (n : E.D) w w)
  have vu : (u : E.D) = ((bil (n : E.D) (w * n))⁻¹ * bil (n : E.D) n) • ax n w := by
    rw [Units.val_mul, val_toU ne, val_toU n5, pure_mul_dd]
  have hu : u ∈ cenM (pw E m) W := mem_cenM_of_mul hn (Units.ext (by
    rw [Units.val_mul u, Units.val_mul _ u, vu, Units.val_mul W, val_toU nw,
      smul_mul_assoc, mul_smul_comm, ax, pure_comm]))
  have hgW : sqU (W : E.D) = g := sqU_hf hg nw
  have hu' : u ∈ cenM (pw E m) g := hgW ▸ cenM_sq hu (scU_comm W u) (sq_eq_sqU W)
  refine exists_inv_of hm hu' (toU_mem_H n6 s6) (conj_inv_of_star hg ?_)
  refine star_mul_of_hf ?_
  rw [Units.val_mul, vu, val_toU n6, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    tt_mul_star h2' h3]

/-- **Inversion.** -/
theorem Hyp.exists_inv {N : Subgroup E.U} {r : ℕ} (hN : Hyp E N r) {f : E.U}
    (hF : f ∈ E.F r) : ∃ g ∈ E.F r, g * f * g⁻¹ * f ∈ N := by
  have : (N.subgroupOf E.S).Normal := ⟨fun n hn g => hN.norm g g.2 n hn⟩
  suffices H : ∃ w ∈ N, ∃ g ∈ E.F r, g * (f * w) * g⁻¹ * (f * w) ∈ pw E (N.relIndex E.S) by
    obtain ⟨w, hw, g, hg, h⟩ := H
    refine ⟨g, hg, ?_⟩
    have := inv_congr (M := N.subgroupOf E.S) (g := ⟨g, hg.2⟩) (f := ⟨f, hF.2⟩)
      (w := ⟨w, hN.le hw⟩) hw (hN.pw_le h)
    exact this
  rcases E.V.eq_empty_or_nonempty with hV | ⟨v0, hv0⟩
  · obtain ⟨c, hc, hcw⟩ := KernelCore.Approx.exists_mul_eq_star_mul E.X.div E.X.a_ne (f : E.D)
    refine ⟨1, one_mem _, ?_⟩
    rw [mul_one]
    exact exists_inv_of (r := r) hN.pos (u := 1) (T := toU c) (one_mem _)
      (mem_H.2 fun v hv => by simp [hV] at hv)
      (by rw [one_mul]; exact conj_inv_of_star hF.2 (by rwa [val_toU (nrd_ne hc)]))
  obtain ⟨n, -, hn, hd, -⟩ := exists_field (wit_pw (E := E) hN.pos r) 1 ∅ (by simp) ∅ (by simp)
  rw [one_mul] at hd
  obtain ⟨e, he1, he0, ho⟩ := KernelCore.Approx.exists_orth E.X.div E.X.a_ne (n : E.D)
  have hee := KernelCore.Approx.bil_self_ne E.X.div he1 he0
  obtain ⟨l, hl, hL⟩ := exists_small (E := E)
    (fun v l => (nrd (lin (qmap (emb v) e) 1 l) ≠ 0 ∧
      Ok (qmap (emb v) (n : E.D)) (qmap (emb v) e) (E.rad r v)
        (sqn (lin (qmap (emb v) e) 1 l))) ∧
      Bd (E.rad r v) (sqn (lin (qmap (emb v) e) 1 l) - 1))
    fun v _ => (eventually_ok_line (rad_pos _ v) (by rw [map_bil]; exact (map_ne_zero _).2 hd)
      (by rw [map_bil]; exact (map_ne_zero _).2 hee) (by rw [map_bil, ho, map_zero])).and (by
      have h0 : lin (qmap (emb v) e) 1 (0 : Kv v) = 1 := by simp [lin]
      have hl : ContinuousAt (fun l : Kv v => lin (qmap (emb v) e) 1 l) 0 :=
        (c_lin continuous_const continuous_const continuous_id).continuousAt
      have h1 : nrd (lin (qmap (emb v) e) 1 (0 : Kv v)) ≠ 0 := by simp [h0]
      refine ev_near (rad_pos r v) (ContinuousAt.comp (g := sqn)
        (f := fun l : Kv v => lin (qmap (emb v) e) 1 l) (continuousAt_sqn h1) hl) ?_
      rw [h0]; simpa [sqn] using KernelCore.Algebra.bd_zero (rad_pos (E := E) r v).le)
  simp only [← map_one (emb _), ← map_lin, ← map_sqn, nrd_qmap, ne_eq, map_eq_zero] at hL
  have hnl := (hL v0 hv0).1.1
  have hg0 : sqU (lin e 1 l) ∈ E.F r := sqU_mem hnl fun v hv => by
    simpa using (hL v hv).2
  obtain ⟨s, hs⟩ := exists_coset (sqU (lin e 1 l))
    (fun v y => Ok (qmap (emb v) (n : E.D)) (hf y) (E.rad r v) y)
    fun v hv => by
      refine eventually_ok (g := id) (f := hf) (rad_pos _ v) continuousAt_id
        (ContinuousAt.smul (f := fun _ => (1 + 1 : Kv v)⁻¹) (g := fun z : E.X.Dv v => 1 + z)
          continuousAt_const (continuousAt_const.add continuousAt_id)) ?_
      rw [val_sqU hnl, map_sqn, map_lin, map_one]
      have := (hL v hv).1.2
      rw [map_sqn, map_lin, map_one] at this
      exact this.line ((map_ne_zero _).2 hl) (by
        rw [← map_one (emb v), ← map_lin, nrd_qmap]; exact (map_ne_zero _).2 hnl)
  obtain ⟨w, hw, x, hx, eq⟩ := hN.exists_rep hF hg0 s
  refine ⟨w, hw, ?_⟩
  rw [eq]
  exact exists_inv_of_ok hN.pos hv0 hn hd (mul_mem hg0.2 hx.2) (hs x hx)

end

end Semilocal.Cr
