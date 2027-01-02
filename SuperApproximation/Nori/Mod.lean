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

public import SuperApproximation.Multiscale.Setup
public import SuperApproximation.Bounded.Layer
public import SuperApproximation.Nori.Core

/-!
# The model modulo `p` and its transfer to ultraproducts
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open Shared (QMat QVec LieModel killing redM redV)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)
open ProductTheory (MGrp)
open Expansion (zred zint zq zr)
open Aut (glue)

noncomputable section

/-! ### Finite groups of matrices -/

section Grp
variable {D : ℕ} {R : Type} [Field R]

/-- An `MGrp` as a subgroup of the units. -/
def grpOf {H : Set (Mat D R)} (hH : MGrp H) : Subgroup (Mat D R)ˣ where
  carrier := {u | (u : Mat D R) ∈ H}
  one_mem' := hH.one
  mul_mem' ha hb := hH.mul _ ha _ hb
  inv_mem' {u} hu := by
    obtain ⟨b, hb, e⟩ := hH.inv _ hu
    change ((u⁻¹ : (Mat D R)ˣ) : Mat D R) ∈ H
    rwa [ProductTheory.inv_unique u.mul_inv e]

/-- The underlying matrix. -/
def gval {H : Set (Mat D R)} (hH : MGrp H) : grpOf hH →* Mat D R :=
  (Units.coeHom _).comp (grpOf hH).subtype

theorem gval_mem {H : Set (Mat D R)} (hH : MGrp H) (u : grpOf hH) : gval hH u ∈ H := u.2

theorem gval_inj {H : Set (Mat D R)} (hH : MGrp H) : Function.Injective (gval hH) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem exists_gval {H : Set (Mat D R)} (hH : MGrp H) {a : Mat D R} (ha : a ∈ H) :
    ∃ u, gval hH u = a := by
  obtain ⟨b, -, e⟩ := hH.inv a ha
  exact ⟨⟨⟨a, b, e, mul_eq_one_comm.1 e⟩, ha⟩, rfl⟩

theorem range_gval {H : Set (Mat D R)} (hH : MGrp H) : Set.range (gval hH) = H :=
  Set.ext fun _ => ⟨fun ⟨u, e⟩ => e ▸ gval_mem hH u, exists_gval hH⟩

theorem mgrp_range {Γ : Type*} [Group Γ] (φ : Γ →* Mat D R) : MGrp (Set.range φ) where
  one := ⟨1, map_one φ⟩
  mul := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, map_mul φ a b⟩
  inv := by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩

/-- The restriction of a matrix to a corner. -/
def cutM {A : Type*} [Ring A] (e g : A) : A := e * g + (1 - e) * 1

theorem cutM_mul {A : Type*} [Ring A] {e g : A} (he : e * e = e) (hg : g * e = e * g) (h : A) :
    cutM e (g * h) = cutM e g * cutM e h := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h3 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, h1, sub_zero]
  have h4 : e * g * (e * h) = e * (g * h) := by
    rw [mul_assoc, ← mul_assoc g, hg, ← mul_assoc, ← mul_assoc, he, mul_assoc]
  have h5 : e * g * (1 - e) = 0 := by
    rw [← hg, mul_assoc, h1, mul_zero]
  simp only [cutM, mul_one, add_mul, mul_add, h4, h5, h3, ← mul_assoc (1 - e), h2, zero_mul,
    add_zero, zero_add]

theorem cutM_one {A : Type*} [Ring A] (e : A) : cutM e 1 = 1 := by simp [cutM]

theorem mul_cutM {A : Type*} [Ring A] {e : A} (he : e * e = e) (g : A) : e * cutM e g = e * g := by
  rw [cutM, mul_one, mul_add, ← mul_assoc, he, mul_sub e 1 e, mul_one, he, sub_self, add_zero]

/-- Restriction to a corner as a homomorphism. -/
def cutHom {A : Type*} [Ring A] {Γ : Type*} [Monoid Γ] (φ : Γ →* A) (e : A) (he : e * e = e)
    (hc : ∀ g, φ g * e = e * φ g) : Γ →* A where
  toFun g := cutM e (φ g)
  map_one' := by rw [map_one, cutM_one]
  map_mul' g h := by rw [map_mul, cutM_mul he (hc g)]

theorem cutHom_apply {A : Type*} [Ring A] {Γ : Type*} [Monoid Γ] (φ : Γ →* A) (e : A)
    (he : e * e = e) (hc : ∀ g, φ g * e = e * φ g) (g : Γ) : cutHom φ e he hc g = cutM e (φ g) :=
  rfl

end Grp

section CharP
variable {D p : ℕ} [hp : Fact p.Prime]

theorem one_add_pow_p {x : Mat D (ZMod p)} (k : ℕ) : (1 + x) ^ p ^ k = 1 + x ^ p ^ k := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [add_pow_expChar_pow_of_commute p k (Commute.one_left x), one_pow]

/-- Elements of `p`-power order are unipotent. -/
theorem nil_of_pow {u : Mat D (ZMod p)} {k : ℕ} (h : u ^ p ^ k = 1) : (u - 1) ^ D = 0 := by
  have := one_add_pow_p (x := u - 1) k
  rw [add_sub_cancel, h, left_eq_add] at this
  exact pow_D ⟨_, this⟩

theorem pow_p_of_nil (hD : D ≤ p) {u : Mat D (ZMod p)} (h : (u - 1) ^ D = 0) : u ^ p = 1 := by
  have := one_add_pow_p (x := u - 1) 1
  rwa [add_sub_cancel, pow_one, pow_eq_zero_of_le hD h, add_zero] at this

theorem nil_of_pow_p {u : Mat D (ZMod p)} (h : u ^ p = 1) : (u - 1) ^ D = 0 :=
  nil_of_pow (k := 1) (by rwa [pow_one])

/-- Jordan's theorem on a corner without unipotent elements. -/
theorem jordan_cut (hD : D ≤ p) {H : Set (Mat D (ZMod p))} (hH : MGrp H) {f : Mat D (ZMod p)}
    (hf : f * f = f) (hc : ∀ g ∈ H, g * f = f * g)
    (hu : ∀ u ∈ H, u ^ p = 1 → f * u = f) {g h : Mat D (ZMod p)} (hg : g ∈ H) (hh : h ∈ H) :
    f * (g ^ jN D * h ^ jN D) = f * (h ^ jN D * g ^ jN D) := by
  classical
  let φ := cutHom (gval hH) f hf fun u => hc _ (gval_mem hH u)
  let ψ := φ.toHomUnits
  have : Fintype ψ.range := Fintype.ofFinite _
  have hcop : p.Coprime (Fintype.card ψ.range) := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hd
    obtain ⟨w, hord⟩ := exists_prime_orderOf_dvd_card p hd
    obtain ⟨u, rfl⟩ := ψ.rangeRestrict_surjective w
    rw [← Subgroup.orderOf_coe] at hord
    change orderOf (ψ u) = p at hord
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos u).ne' p
      hp.out.ne_one
    have h1 : (u ^ m) ^ p ^ k = 1 := by rw [← pow_mul, mul_comm, ← hkm, pow_orderOf_eq_one]
    have h2 : gval hH (u ^ m) ^ p = 1 :=
      pow_p_of_nil hD (nil_of_pow (k := k) (by rw [← map_pow, h1, map_one]))
    have h3 : ψ (u ^ m) = 1 := Units.ext (show cutM f (gval hH (u ^ m)) = 1 by
      rw [cutM, hu _ (gval_mem hH _) h2]; simp)
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, hord] at h3
    exact hm h3
  obtain ⟨u, rfl⟩ := exists_gval hH hg
  obtain ⟨v, rfl⟩ := exists_gval hH hh
  have := congrArg (f * ·) (jN_spec hcop ((Units.coeHom _).comp ψ.range.subtype)
    (ψ.rangeRestrict u) (ψ.rangeRestrict v))
  change f * (φ u ^ jN D * φ v ^ jN D) = f * (φ v ^ jN D * φ u ^ jN D) at this
  simp only [← map_pow, ← map_mul] at this
  have hφ : ∀ w, f * φ w = f * gval hH w := fun w => mul_cutM hf _
  rw [hφ, hφ] at this
  simpa using this

/-- An element of order `p` outside a subgroup gives `p` disjoint cosets. -/
theorem card_mul_le {H A : Set (Mat D (ZMod p))} (hH : MGrp H) (hA : MGrp A) (hHA : H ⊆ A)
    {u : Mat D (ZMod p)} (hu : u ∈ A) (hup : u ^ p = 1) (hn : u ∉ H) :
    p * H.ncard ≤ A.ncard := by
  have key : ∀ i j : ℕ, i ≤ j → j < p → ∀ a ∈ H, ∀ b ∈ H, u ^ i * a = u ^ j * b → i = j := by
    intro i j hij hj a ha b hb e
    by_contra hne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨b', hb', hbb⟩ := hH.inv b hb
    have hui : IsUnit (u ^ i) := (IsUnit.of_pow_eq_one hup hp.out.ne_zero).pow i
    rw [pow_add, mul_assoc] at e
    have e' := hui.mul_left_cancel e
    have hk : u ^ k ∈ H := by
      have : u ^ k = a * b' := by rw [e', mul_assoc, hbb, mul_one]
      rw [this]; exact hH.mul _ ha _ hb'
    have hcop : k.Coprime p := (hp.out.coprime_iff_not_dvd.2 fun hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by omega)).symm
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
    have := MGrp_pow hH hk m
    rw [← pow_mul, ← Nat.div_add_mod (k * m) p, hm, pow_add, pow_mul, hup, one_pow, one_mul,
      pow_one] at this
    exact hn this
  have : (Set.univ : Set (Fin p × H)).ncard ≤ A.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => u ^ (x.1 : ℕ) * x.2) (fun x _ =>
      hA.mul _ (MGrp_pow hA hu _) _ (hHA x.2.2)) ?_
    rintro ⟨i, a, ha⟩ - ⟨j, b, hb⟩ - e
    have : i = j := Fin.ext (by
      rcases le_total (i : ℕ) j with h | h
      · exact key i j h j.2 a ha b hb e
      · exact (key j i h i.2 b hb a ha e.symm).symm)
    subst this
    have hui : IsUnit (u ^ (i : ℕ)) := (IsUnit.of_pow_eq_one hup hp.out.ne_zero).pow i
    exact Prod.ext rfl (Subtype.ext (hui.mul_left_cancel e))
  simpa [Set.ncard_univ, Nat.card_prod] using this

end CharP

/-! ### The model modulo `p` -/

variable (𝔤 : LieModel) (p : ℕ)

/-- The Killing retraction modulo `p`. -/
def prM (Y : Mat 𝔤.D (ZMod p)) : Vec 𝔤.D (ZMod p) :=
  redM p (killing 𝔤.ad)⁻¹ *ᵥ fun i => (redM p (𝔤.ad (Pi.single i 1)) * Y).trace

variable {p}

/-- The test vector modulo `p`. -/
def wvM (g : Mat 𝔤.D (ZMod p)) : Vec 𝔤.D (ZMod p) := prM 𝔤 p (g ^ jN 𝔤.D - 1)

/-- The logarithm modulo `p`. -/
def lgM [Fact p.Prime] (u : Mat 𝔤.D (ZMod p)) : Vec 𝔤.D (ZMod p) := prM 𝔤 p (lg u)

/-- Invertible automorphisms modulo `p`. -/
def autM (p : ℕ) : Set (Mat 𝔤.D (ZMod p)) := {u | 𝔤.IsAutMod p u ∧ IsUnit u}

/-- Central idempotents modulo `p`. -/
def IdemM (e : Mat 𝔤.D (ZMod p)) : Prop := Expansion.Idem (zred 𝔤 p) e

/-- Automorphisms modulo `p` supported on `e`. -/
def autEM (e : Mat 𝔤.D (ZMod p)) : Set (Mat 𝔤.D (ZMod p)) :=
  {g | g ∈ autM 𝔤 p ∧ (1 - e) * g = 1 - e}

/-- The test modulo `p`. -/
def CritM (e : Mat 𝔤.D (ZMod p)) (H : Set (Mat 𝔤.D (ZMod p))) : Prop :=
  ∀ f, IdemM 𝔤 f → e * f = f → (∀ h ∈ H, f *ᵥ wvM 𝔤 h = 0) → f = 0

/-- `G` spans the adjoint operators on `e` modulo `p`. -/
def SpansM (e : Mat 𝔤.D (ZMod p)) (G : Set (Mat 𝔤.D (ZMod p))) : Prop :=
  ∀ x, e * 𝔤.adMod p x ∈ Submodule.span (ZMod p) ((e * ·) '' G)

/-- The logarithms of the elements of order dividing `p` in `H`. -/
def logsM [Fact p.Prime] (H : Set (Mat 𝔤.D (ZMod p))) : Set (Vec 𝔤.D (ZMod p)) :=
  lgM 𝔤 '' {u ∈ H | u ^ p = 1}

variable {𝔤}

/-! ### Transfer -/

namespace UP
variable {W : UP} {D : ℕ}

theorem m_rm (x : QMat D) : W.m D (fun n => redM (W.p n) x) = rm W.K x := m_red x

theorem v_rv (x : QVec D) : W.v (fun n => redV (W.p n) x) = rv W.K x :=
  funext fun i => π_rat (x i)

theorem m_ex (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => ex (a n)) = ex (W.m D a) := by
  simp only [ex, m_sum, m_smul, m_pow, π_inv, π_natCast]

theorem m_lg (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => lg (a n)) = lg (W.m D a) := by
  simp only [lg, div_eq_mul_inv, m_sum, m_smul, m_pow, m_sub, m_one']
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have : ((-1 : W.K) ^ (i + 1)) = W.π fun n => (-1 : W.F n) ^ (i + 1) := by
    rw [show ((-1 : W.K) ^ (i + 1)) = (((-1 : ℤ) ^ (i + 1) : ℤ) : W.K) by simp, ← π_intCast]
    congr 1; funext n; simp
  rw [this, ← π_natCast, ← π_inv, ← map_mul]; rfl

theorem m_cut (e a : ∀ n, Mat 𝔤.D (W.F n)) :
    W.m _ (fun n => cutM (e n) (a n)) = glue (W.m _ e) (W.m _ a) 1 := by
  simp [cutM, glue]

theorem m_list_prod {ι : Type} (l : List ι) (f : ι → ∀ n, Mat D (W.F n)) :
    W.m D (fun n => (l.map fun i => f i n).prod) = (l.map fun i => W.m D (f i)).prod := by
  induction l with
  | nil => exact map_one _
  | cons i l ih => simp only [List.map_cons, List.prod_cons, m_mul, ih]

theorem m_exProd {d : ℕ} (y : Fin d → ∀ n, Mat D (W.F n)) (t : ∀ n, Fin d → W.F n) :
    W.m D (fun n => exProd (fun i => y i n) (t n)) = exProd (fun i => W.m D (y i)) (W.v t) := by
  simp only [exProd, List.ofFn_eq_map]
  rw [m_list_prod _ fun i n => ex (t n i • y i n)]
  simp only [m_ex, m_smul]; rfl

theorem m_ad (x : ∀ n, Vec 𝔤.D (W.F n)) :
    W.m _ (fun n => 𝔤.adMod (W.p n) (x n)) = ad 𝔤 W.K (W.v x) := by
  simp only [LieModel.adMod, ad_apply, m_sum, m_smul, m_rm]; rfl

theorem v_pr (a : ∀ n, Mat 𝔤.D (W.F n)) :
    W.v (fun n => prM 𝔤 (W.p n) (a n)) = pr 𝔤 W.K (W.m _ a) := by
  simp only [prM, m_mulVec, m_rm, pr_apply]
  congr 1; funext i
  rw [ktr_apply, ad_single, ← m_rm, ← m_mul, ← m_trace]; rfl

theorem v_wv (a : ∀ n, Mat 𝔤.D (W.F n)) : W.v (fun n => wvM 𝔤 (a n)) = wv (W.m _ a) := by
  simp only [wvM, v_pr, m_sub, m_pow, m_one']; rfl

theorem v_lg (a : ∀ n, Mat 𝔤.D (W.F n)) : W.v (fun n => lgM 𝔤 (a n)) = Lg (W.m _ a) := by
  simp only [lgM, v_pr, m_lg]; rfl

/-- A choice of representatives. -/
def repM (x : Mat D W.K) : ∀ n, Mat D (W.F n) := (m_surj x).choose
theorem m_repM (x : Mat D W.K) : W.m D (repM x) = x := (m_surj x).choose_spec

/-- Representatives inside an internal set. -/
def repIn {A : ∀ n, Set (Mat D (W.F n))} (hA : ∀ n, (A n).Nonempty) (x : Mat D W.K) :
    ∀ n, Mat D (W.F n) := fun n =>
  open Classical in if repM x n ∈ A n then repM x n else (hA n).some

theorem repIn_mem {A : ∀ n, Set (Mat D (W.F n))} (hA : ∀ n, (A n).Nonempty) (x : Mat D W.K)
    (n : ℕ) : repIn hA x n ∈ A n := by
  unfold repIn; split_ifs with h
  exacts [h, (hA n).some_mem]

theorem m_repIn {A : ∀ n, Set (Mat D (W.F n))} (hA : ∀ n, (A n).Nonempty) {x : Mat D W.K}
    (hx : x ∈ W.SM A) : W.m D (repIn hA x) = x := by
  rw [← m_repM x] at hx
  exact (m_eq.2 ((mem_SM.1 hx).mono fun n hn => by simp [repIn, hn])).trans (m_repM x)

theorem mgrp_SM {A : ∀ n, Set (Mat D (W.F n))} (hA : W.Ev fun n => MGrp (A n)) :
    MGrp (W.SM A) where
  one := ⟨fun _ => 1, hA.mono fun _ h => h.one, map_one _⟩
  mul := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨fun n => a n * b n, by
      filter_upwards [hA, ha, hb] with n h h1 h2 using h.mul _ h1 _ h2, m_mul a b⟩
  inv := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ev_ex (P := fun n b => b ∈ A n ∧ a n * b = 1)
      ((hA.and ha).mono fun n h => h.1.inv _ h.2)
    exact ⟨_, ⟨b, hb.mono fun _ h => h.1, rfl⟩, by
      rw [← m_mul, m_one]; exact hb.mono fun _ h => h.2⟩

theorem SM_image (A : ∀ n, Set (Mat D (W.F n))) (f : ∀ n, Mat D (W.F n) → Mat D (W.F n))
    (F : Mat D W.K → Mat D W.K) (hf : ∀ a, W.m D (fun n => f n (a n)) = F (W.m D a)) :
    W.SM (fun n => f n '' A n) = F '' W.SM A := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := ev_ex (P := fun n a => a ∈ A n ∧ f n a = b n) hb
    exact ⟨_, ⟨a, ha.mono fun _ h => h.1, rfl⟩, by
      rw [← hf]; exact m_eq.2 (ha.mono fun _ h => h.2)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ha.mono fun n h => ⟨_, h, rfl⟩, hf a⟩

theorem S_image (A : ∀ n, Set (Mat D (W.F n))) (f : ∀ n, Mat D (W.F n) → Vec D (W.F n))
    (F : Mat D W.K → Vec D W.K) (hf : ∀ a, W.v (fun n => f n (a n)) = F (W.m D a)) :
    W.S (fun n => f n '' A n) = F '' W.SM A := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := ev_ex (P := fun n a => a ∈ A n ∧ f n a = b n) hb
    exact ⟨_, ⟨a, ha.mono fun _ h => h.1, rfl⟩, by
      rw [← hf]; exact v_eq.2 (ha.mono fun _ h => h.2)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ha.mono fun n h => ⟨_, h, rfl⟩, (hf a).symm⟩

theorem unit_iff {a : ∀ n, Mat D (W.F n)} : IsUnit (W.m D a) ↔ W.Ev fun n => IsUnit (a n) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := m_surj (u.inv)
    have : W.m D (fun n => a n * b n) = 1 := by rw [m_mul, hb, ← hu]; exact u.val_inv
    exact (m_one.1 this).mono fun n h => ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, rfl⟩
  · intro h
    obtain ⟨b, hb⟩ := ev_ex (P := fun n b => a n * b = 1)
      (h.mono fun n ⟨u, hu⟩ => ⟨u.inv, hu ▸ u.val_inv⟩)
    have : W.m D a * W.m D b = 1 := by rw [← m_mul, m_one]; exact hb
    exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, rfl⟩

/-! #### Automorphisms -/

theorem redM_zsmul_sum {ι : Type} [Fintype ι] {q : ℕ} (z : ι → ℤ) (x : ι → QMat D)
    (hx : ∀ i, Shared.IntM (x i)) :
    redM q (∑ i, z i • x i) = ∑ i, z i • redM q (x i) := by
  choose y hy using fun i => Expansion.exists_zq (hx i)
  simp only [← hy, ← map_zsmul, ← map_sum, Expansion.redM_zq]

theorem aut_iff {a : ∀ n, Mat 𝔤.D (W.F n)} :
    Aut (W.m _ a) ↔ W.Ev fun n => a n ∈ autM 𝔤 (W.p n) := by
  have hz : ∀ k, (W.m _ a * rm W.K (zf 𝔤 k) = rm W.K (zf 𝔤 k) * W.m _ a) ↔
      W.Ev fun n => a n * redM (W.p n) (zf 𝔤 k) = redM (W.p n) (zf 𝔤 k) * a n := fun k => by
    rw [← m_rm, ← m_mul, ← m_mul, m_eq]
  have hh : ∀ x : ∀ n, Vec 𝔤.D (W.F n),
      (W.m _ a * ad 𝔤 W.K (W.v x) = ad 𝔤 W.K (W.m _ a *ᵥ W.v x) * W.m _ a) ↔
      W.Ev fun n => a n * 𝔤.adMod _ (x n) = 𝔤.adMod _ (a n *ᵥ x n) * a n := fun x => by
    rw [← m_mulVec, ← m_ad, ← m_ad, ← m_mul, ← m_mul, m_eq]
  constructor
  · intro h
    have h1 : W.Ev fun n => ∀ k, a n * redM (W.p n) (zf 𝔤 k) = redM (W.p n) (zf 𝔤 k) * a n :=
      eventually_all.2 fun k => (hz k).1 (mem_EK.1 h.mem k)
    have h2 := ev_all (P := fun n x => a n * 𝔤.adMod _ x = 𝔤.adMod _ (a n *ᵥ x) * a n)
      fun x => (hh x).1 (h.hom _)
    filter_upwards [h1, h2, unit_iff.1 h.unit] with n h1 h2 h3
    refine ⟨⟨fun i c => ?_, h2⟩, h3⟩
    obtain ⟨z, hz⟩ := exists_int_zf i c
    rw [← hz, redM_zsmul_sum _ _ fun j => zf_int ⟨i, j⟩, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, h1 ⟨i, j⟩]
  · intro h
    refine ⟨⟨unit_iff.2 (h.mono fun _ h => h.2), fun x => ?_⟩,
      mem_EK.2 fun k => (hz k).2 (h.mono fun _ h => h.1.1 k.1 _)⟩
    obtain ⟨x, rfl⟩ := v_surj x
    exact (hh x).2 (h.mono fun _ h => h.1.2 _)

/-! #### The center -/

theorem zf_mem_zred (q : ℕ) (k : ZI 𝔤) : redM q (zf 𝔤 k) ∈ zred 𝔤 q := by
  classical
  refine (Expansion.mem_zred 𝔤).2 ⟨_, ⟨Pi.single k.1 (ob _ k.2 : 𝔤.K k.1), ?_⟩, zf_int k, rfl⟩
  rw [sum_eq_single k.1 (fun i _ hi => by simp [hi]) (by simp)]
  simp [zf]

theorem zred_comm_ad {q : ℕ} {z : Mat 𝔤.D (ZMod q)} (hz : z ∈ zred 𝔤 q) (x : Vec 𝔤.D (ZMod q)) :
    z * 𝔤.adMod q x = 𝔤.adMod q x * z := by
  obtain ⟨z, hz, rfl⟩ := hz
  rw [LieModel.adMod, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  obtain ⟨y, hy⟩ := Expansion.exists_zq (𝔤.ad_int (Pi.single i 1) fun j => by
    rw [Pi.single_apply]; split_ifs <;> simp)
  rw [← hy, Expansion.redM_zq, ← map_mul, ← map_mul]
  congr 1
  refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_
  change zq _ _ = zq _ _
  rw [map_mul, map_mul, hy]
  exact (Expansion.comm_of_mem_Z 𝔤 (Calculus.Ad.ad_mem_E _) ((Expansion.mem_zint 𝔤).1 hz)).symm

theorem ZK_iff {a : ∀ n, Mat 𝔤.D (W.F n)} :
    W.m _ a ∈ ZK 𝔤 W.K ↔ W.Ev fun n => a n ∈ zred 𝔤 (W.p n) := by
  constructor
  · intro h
    have key : ∃ b, W.m _ b = W.m _ a ∧ ∀ n, b n ∈ zred 𝔤 (W.p n) := by
      generalize W.m _ a = x at h
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hx
        exact ⟨_, m_rm _, fun n => zf_mem_zred _ k⟩
      | zero => exact ⟨_, m_zero', fun _ => zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨b, rfl, hb⟩ := hx; obtain ⟨c, rfl, hc⟩ := hy
        exact ⟨_, m_add b c, fun n => add_mem (hb n) (hc n)⟩
      | smul r x _ hx =>
        obtain ⟨b, rfl, hb⟩ := hx; obtain ⟨c, rfl⟩ := surj r
        exact ⟨_, m_smul c b, fun n => by
          change c n • b n ∈ _
          rw [← ZMod.natCast_zmod_val (c n), Nat.cast_smul_eq_nsmul]
          exact nsmul_mem (hb n) _⟩
    obtain ⟨b, e, hb⟩ := key
    exact (m_eq.1 e).mono fun n hn => hn ▸ hb n
  · intro h
    refine mem_ZK fun x => ?_
    obtain ⟨x, rfl⟩ := v_surj x
    rw [← m_ad, ← m_mul, ← m_mul, m_eq]
    exact h.mono fun n hn => zred_comm_ad hn _

theorem idem_iff {a : ∀ n, Mat 𝔤.D (W.F n)} :
    Idem (W.m _ a) ↔ W.Ev fun n => IdemM 𝔤 (a n) := by
  constructor
  · intro h
    exact (ZK_iff.1 h.mem).and (m_eq.1 (by rw [m_mul]; exact h.idem))
  · intro h
    exact ⟨ZK_iff.2 (h.mono fun _ h => h.1), by rw [← m_mul, m_eq]; exact h.mono fun _ h => h.2⟩

theorem autE_iff {e a : ∀ n, Mat 𝔤.D (W.F n)} :
    W.m _ a ∈ AutE (W.m _ e) ↔ W.Ev fun n => a n ∈ autEM 𝔤 (e n) := by
  change _ ∧ _ ↔ W.Ev fun n => _ ∧ _
  rw [aut_iff, ← m_one', ← m_sub, ← m_mul, m_eq]
  exact eventually_and.symm

theorem SM_autE (e : ∀ n, Mat 𝔤.D (W.F n)) : W.SM (fun n => autEM 𝔤 (e n)) = AutE (W.m _ e) := by
  ext x; obtain ⟨a, rfl⟩ := m_surj x; rw [mem_SM, autE_iff]

theorem crit_iff {e : ∀ n, Mat 𝔤.D (W.F n)} {H : ∀ n, Set (Mat 𝔤.D (W.F n))} :
    Crit (W.m _ e) (W.SM H) ↔ W.Ev fun n => CritM 𝔤 (e n) (H n) := by
  have key : ∀ f : ∀ n, Mat 𝔤.D (W.F n),
      (Idem (W.m _ f) → W.m _ e * W.m _ f = W.m _ f → (∀ h ∈ W.SM H, W.m _ f *ᵥ wv h = 0) →
        W.m _ f = 0) ↔ W.Ev fun n => IdemM 𝔤 (f n) → e n * f n = f n →
          (∀ h ∈ H n, f n *ᵥ wvM 𝔤 h = 0) → f n = 0 := fun f => by
    have h0 : (∀ h ∈ W.SM H, W.m _ f *ᵥ wv h = 0) ↔
        W.Ev fun n => ∀ h ∈ H n, f n *ᵥ wvM 𝔤 h = 0 := by
      have k : ∀ a, W.m _ f *ᵥ wv (W.m _ a) = 0 ↔ W.Ev fun n => f n *ᵥ wvM 𝔤 (a n) = 0 :=
        fun a => by rw [← v_wv, ← m_mulVec, ← v_zero, v_eq]
      constructor
      · intro h
        exact ev_all fun a => Ultrafilter.eventually_imp.2 fun ha => (k a).1 (h _ ⟨a, ha, rfl⟩)
      · rintro h _ ⟨a, ha, rfl⟩
        exact (k a).2 ((h.and ha).mono fun _ h => h.1 _ h.2)
    rw [idem_iff, ← m_mul, m_eq, h0, m_zero]
    simp only [Ev, Ultrafilter.eventually_imp]
  exact ⟨fun h => ev_all fun f => (key f).1 (h _), fun h x => by
    obtain ⟨f, rfl⟩ := m_surj x; exact (key f).2 (h.mono fun _ h => h _)⟩

theorem spans_iff {e : ∀ n, Mat 𝔤.D (W.F n)} {G : ∀ n, Set (Mat 𝔤.D (W.F n))} :
    Spans (W.m _ e) (W.SM G) ↔ W.Ev fun n => SpansM 𝔤 (e n) (G n) := by
  have key : ∀ x, (W.m _ e * ad 𝔤 W.K (W.v x) ∈ Submodule.span W.K ((W.m _ e * ·) '' W.SM G)) ↔
      W.Ev fun n => e n * 𝔤.adMod _ (x n) ∈ Submodule.span (W.F n) ((e n * ·) '' G n) :=
    fun x => by
      rw [← m_ad, ← m_mul, ← SM_image G (fun n g => e n * g) _ fun a => m_mul e a, mem_span_m]
  exact ⟨fun h => ev_all fun x => (key x).1 (h _), fun h x => by
    obtain ⟨x, rfl⟩ := v_surj x; exact (key x).2 (h.mono fun _ h => h _)⟩

theorem S_logs (H : ∀ n, Set (Mat 𝔤.D (W.F n))) :
    W.S (fun n => logsM 𝔤 (H n)) = Lg '' W.SM fun n => {u ∈ H n | u ^ W.p n = 1} :=
  S_image _ _ _ v_lg

/-- Elements of order dividing `p` become unipotent. -/
theorem nil_of_SM {H : ∀ n, Set (Mat 𝔤.D (W.F n))} {u : Mat 𝔤.D W.K}
    (hu : u ∈ W.SM fun n => {u ∈ H n | u ^ W.p n = 1}) : u ∈ W.SM H ∧ (u - 1) ^ 𝔤.D = 0 := by
  obtain ⟨a, ha, rfl⟩ := hu
  refine ⟨⟨a, ha.mono fun _ h => h.1, rfl⟩, ?_⟩
  rw [← m_one', ← m_sub, ← m_pow, m_zero]
  exact ha.mono fun _ h => nil_of_pow_p h.2

theorem mem_SM_unip {H : ∀ n, Set (Mat 𝔤.D (W.F n))} {u : Mat 𝔤.D W.K} (hu : u ∈ W.SM H)
    (hn : (u - 1) ^ 𝔤.D = 0) : u ∈ W.SM fun n => {u ∈ H n | u ^ W.p n = 1} := by
  obtain ⟨a, ha, rfl⟩ := hu
  rw [← m_one', ← m_sub, ← m_pow, m_zero] at hn
  exact ⟨a, by filter_upwards [ha, hn, W.ev_gt 𝔤.D] with n h1 h2 h3 using
    ⟨h1, pow_p_of_nil h3.le h2⟩, rfl⟩

end UP

end

end StrongApprox
