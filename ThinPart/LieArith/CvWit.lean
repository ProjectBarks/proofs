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

public import ThinPart.LieArith.CvBorel

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Recognition of elements of the group through translates by integral unipotents -/

/-- The positive part of a vector. -/
def posV (X : Dat) {R : Type} [Zero R] (x : Vec X.D R) : Vec X.D R :=
  fun i => if 1 ≤ X.dl (μ0 X.S) i then x i else 0

theorem upV_posV (X : Dat) {F : Type} [Field F] (x : Vec X.D F) :
    UpV (X.dl (μ0 X.S)) 1 (posV X x) := fun i h => if_neg (not_le.2 h)

theorem posV_eq {X : Dat} {F : Type} [Field F] {x : Vec X.D F} (h : UpV (X.dl (μ0 X.S)) 1 x) :
    posV X x = x := funext fun i => by
  unfold posV; split_ifs with h'
  · rfl
  · exact (h i (not_le.1 h')).symm

section Dense
variable {F : Type} [Field F] [CharZero F]

/-- A function on vectors that is polynomial along each coordinate line and vanishes at all
points with natural coordinates vanishes everywhere. -/
theorem eq_zero_of_nat {m : ℕ} {f : Vec m F → F}
    (hf : ∀ x i, (fun t : F => f (Function.update x i t)) ∈ pl F)
    (h : ∀ a : Fin m → ℕ, f (fun i => a i) = 0) (x : Vec m F) : f x = 0 := by
  suffices ∀ s : Finset (Fin m), ∀ x : Vec m F, (∀ i ∉ s, ∃ a : ℕ, x i = a) → f x = 0 from
    this univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose a ha using fun i => hx i (notMem_empty i)
    rw [funext ha]; exact h a
  | insert i s hi ih =>
    intro x hx
    have := pl_eq_zero (hf x i) (Set.infinite_range_of_injective (Nat.cast_injective (R := F)))
      (by
        rintro _ ⟨a, rfl⟩
        refine ih _ fun j hj => ?_
        by_cases e : j = i
        · subst e; exact ⟨a, Function.update_self ..⟩
        · rw [Function.update_of_ne e]; exact hx j (by simp [e, hj])) (x i)
    simpa using this

theorem pl_update {m : ℕ} (x : Vec m F) (i j : Fin m) :
    (fun t : F => Function.update x i t j) ∈ pl F := by
  by_cases e : j = i
  · subst e; simp only [Function.update_self]; exact pl_id
  · simp only [Function.update_of_ne e]; exact (pl F).algebraMap_mem (x j)

theorem inA_lin {m n : ℕ} (L : Vec m F →ₗ[F] Mat n F) {y : F → Vec m F}
    (hy : ∀ j, (fun t => y t j) ∈ pl F) : InA (pl F) fun t => L (y t) := by
  have : (fun t => L (y t)) = fun t => ∑ j, y t j • L (Pi.single j 1) := funext fun t => by
    conv_lhs => rw [pi_eq_sum_univ' (y t)]
    simp [map_sum]
  rw [this]
  exact InA.sum _ fun j _ => (InA.const _).smul (hy j)

end Dense

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F}

/-- A regular function along an affine line in the positive unipotent algebra. -/
theorem pl_posV {f : Pr X F → F} (hf : f ∈ rgA X F) (g : Pr X F) (x : Vec X.D F) (i : Fin X.D) :
    (fun t : F => f (P.E (posV X (Function.update x i t)) * g)) ∈ pl F := by
  let y : F → Vec X.D F := fun t => posV X (Function.update x i t)
  have hy : ∀ j, (fun t => y t j) ∈ pl F := fun j => by
    simp only [y, posV]
    split_ifs
    · exact pl_update x i j
    · exact (pl F).zero_mem
  have hn : ∀ t, P.Nil (y t) := fun t => P.nil_of_upV (upV_posV X _)
  refine rgA_comp (γ := fun t => P.E (y t) * g) (InA.mul ?_ (InA.const _))
    (InA.mul ?_ (InA.const _)) hf
  · simp only [fun t => coe_E_fst (hn t)]; exact (inA_lin P.τ hy).exp
  · simp only [fun t => coe_E_snd (hn t)]; exact (inA_lin (adL P.c) hy).exp

/-- The relations extend from integral translates to all translates. -/
theorem idn_of_nat {Q : Coef X F} {g : Pr X F}
    (h : ∀ a : Fin X.D → ℕ, Q.Idn (P.E (posV X fun i => a i) * g).1
      (P.E (posV X fun i => a i) * g).2) (x : Vec X.D F) :
    Q.Idn (P.E (posV X x) * g).1 (P.E (posV X x) * g).2 := by
  have key : ∀ f f' : Pr X F → F, f ∈ rgA X F → f' ∈ rgA X F →
      (∀ a : Fin X.D → ℕ, f (P.E (posV X fun i => a i) * g) = f' (P.E (posV X fun i => a i) * g)) →
      f (P.E (posV X x) * g) = f' (P.E (posV X x) * g) := fun f f' hf hf' h =>
    sub_eq_zero.1 (eq_zero_of_nat (f := fun x => (f - f') (P.E (posV X x) * g))
      (pl_posV (sub_mem hf hf') g) (fun a => sub_eq_zero.2 (h a)) x)
  have h0 : (fun g : Pr X F => Coef.ψ0 X g.2) ∈ rgA X F := rgA_snd.mnr _
  exact ⟨key _ _ h0 Coef.Ok.rgA_prod fun a => (h a).1, fun j =>
    key _ _ (mul_mem h0 (Coef.Ok.rgA_mp _)) (mul_mem (rgA_snd.mnr (ge (X.dl (μj X.S j)) 1))
      (Coef.Ok.rgA_mp _)) fun a => (h a).2 j⟩

/-- An element fixing the standard coweight has nonzero minors. -/
theorem big_of_fix {u : Pr X F} (hu : u ∈ P.Nrm) (h : ac u (P.H (μ0 X.S)) = P.H (μ0 X.S)) :
    X.big (μ0 X.S) (u.2 : Mat X.D F) ≠ 0 := by
  have key : ∀ k, mnr (ge (X.dl (μ0 X.S)) k) (u.2 : Mat X.D F) ≠ 0 := fun k => by
    have h1 : ∀ i l, ge (X.dl (μ0 X.S)) k i → ge (X.dl (μ0 X.S)) k l = false →
        (u.2 : Mat X.D F) i l = 0 := fun i l hi hl => by
      have e := congrFun (ac_br hu (P.H (μ0 X.S)) (Pi.single l 1)) i
      rw [h, show br P.c (P.H (μ0 X.S)) (Pi.single l 1) =
        (X.dl (μ0 X.S) l : F) • Pi.single l 1 from funext fun j => by
          rw [br_H]; by_cases e : j = l <;> simp [e], ac_smul, br_H, Pi.smul_apply, smul_eq_mul,
        ac_single] at e
      refine (mul_eq_mul_right_iff.1 e).resolve_left fun e => ?_
      rw [ge_f] at hl; rw [ge_iff] at hi
      have := Int.cast_injective e; omega
    have h2 := mnr_mul (B := ((u.2⁻¹ : (Mat X.D F)ˣ) : Mat X.D F)) (.inl h1)
    rw [Units.mul_inv, mnr_one] at h2
    exact left_ne_zero_of_mul (h2 ▸ one_ne_zero)
  exact mul_ne_zero (key 1) (key 0)

theorem act_one_of_dom (hS : Sgn X.S) {π : Equiv.Perm (Fin X.S.m)} (hπ : X.S.IsAut π)
    (h : ∀ j, 0 ≤ RSys.act π (fun _ => (1 : ℤ)) j) :
    RSys.act π (fun _ => (1 : ℤ)) = fun _ => 1 := by
  have hw : ∀ j, 0 < RSys.act π (fun _ => (1 : ℤ)) j := fun j =>
    (h j).lt_of_ne fun e => hS.ne _ e.symm
  have hs := simple_of_pos hS hπ fun i => by
    rw [← ev_pos_iff hS hw, hπ.ev_act]; rfl
  have e : hgt X.S = fun i => hgt X.S (π i) := funext fun i => by
    rw [hgt, hgt, hπ.ev_pull]
    congr 1; funext j; obtain ⟨l, hl⟩ := hs j; rw [hl, X.S.ev_s]
  funext j
  have := congrFun e (π.symm (X.S.s j))
  rw [Equiv.apply_symm_apply, hgt_s] at this
  exact this

theorem Pm.act_int {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π)
    {w w' : Fin X.S.r → ℤ} (e : ac u (P.R.cart (cst F w)) = P.R.cart (cst F w')) :
    RSys.act π w = w' := by
  rw [h.cart, cst_act] at e
  exact funext fun j => Int.cast_injective (α := F) (congrFun (P.R.cart_injective e) j)

variable [IsAlgClosed F]

/-- Every compatible pair has a left translate by the unipotent group with nonzero minors. -/
theorem exists_big_nrm (hS : Sgn X.S) {g : Pr X F} (hg : g ∈ P.Nrm) :
    ∃ w ∈ P.U (μ0 X.S), X.big (μ0 X.S) ((w * g).2 : Mat X.D F) ≠ 0 := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hn⟩ := exists_nc (P := P) (aut hg)
  have hn' : P.NC (u * g) := ⟨mul_mem (G0_le_Nrm hu) hg, hn.2⟩
  obtain ⟨u', hu', w', hw', e2⟩ := exists_dom (P := P) hS (RSys.act hn'.tr.perm fun _ => 1)
  have e3 : ac (u' * (u * g)) (P.R.cart (cst F fun _ => 1)) = P.R.cart (cst F w') := by
    rw [ac_mul, hn'.pm.cart, cst_act, e2]
  have hn3 : P.NC (u' * (u * g)) := by
    rw [← inv_inv (u' * (u * g))]
    refine (nc_of_ac (inv_mem (mul_mem (G0_le_Nrm hu') hn'.1)) (t := cst F w') (t' := cst F fun _ => 1)
      (fun i => by rw [ev_cst]; exact Int.cast_ne_zero.2 (hS.ne i)) ?_).inv
    rw [← e3, ac_inv_ac]
  obtain rfl : w' = fun _ => 1 := by
    rw [← hn3.pm.act_int e3] at hw' ⊢; exact act_one_of_dom hS hn3.pm.isAut hw'
  refine exists_big hS (mul_mem hu' hu) (big_of_fix (P := P) (u := u' * u * g)
    (by rw [mul_assoc]; exact hn3.1) ?_)
  rw [mul_assoc, H, μ0, lift_spec, cst_smul, P.R.cart_smul, ac_smul, e3]

/-- **Recognition through integral translates.** -/
theorem Coef.Ok.mem_of_idn (hS : Sgn X.S) {Q : Coef X F} {M : Submonoid (Mat X.n F)}
    (hQ : Coef.Ok P Q M) {g : Pr X F} (hg : g ∈ P.Nrm) (hM : (g.1 : Mat X.n F) ∈ M)
    (h : ∀ a : Fin X.D → ℕ, Q.Idn (P.E (posV X fun i => a i) * g).1
      (P.E (posV X fun i => a i) * g).2) : g ∈ P.G0 := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hb⟩ := exists_big_nrm hS hg
  have hi := idn_of_nat h x
  rw [posV_eq hx] at hi
  refine hQ.mem_of_tst hS hg hM (E_mem_U hx) ⟨hb.isUnit, fun j => IsUnit.mk0 _ fun h0 =>
    (mul_ne_zero_iff.1 hb).1 ?_, hi⟩
  change Coef.ψ0 X _ = 0
  rw [hi.1, prod_eq_zero (mem_univ j) h0]; simp

end Rep

end

end LieArith.Cv
