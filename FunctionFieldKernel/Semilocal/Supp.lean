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

public import FunctionFieldKernel.Semilocal.Near

/-!
# Binorms near `1`, centralizers modulo powers, and supplements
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
open KernelCore.Embed (IsNorm nrm nrms)
open scoped commutatorElement

noncomputable section

/-! ### Group theory -/

section Grp
variable {G : Type} [Group G]

/-- The centralizer of `x` modulo a normal subgroup `M`. -/
def cenM (M : Subgroup G) [M.Normal] (x : G) : Subgroup G where
  carrier := {u | u * x * u⁻¹ * x⁻¹ ∈ M}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change _ * x * _ * x⁻¹ ∈ M
    rw [show a * b * x * (a * b)⁻¹ * x⁻¹ = a * (b * x * b⁻¹ * x⁻¹) * a⁻¹ * (a * x * a⁻¹ * x⁻¹) by
      group]
    exact mul_mem (Subgroup.Normal.conj_mem _ hb a) ha
  inv_mem' {a} ha := by
    change _ * x * _ * x⁻¹ ∈ M
    rw [show a⁻¹ * x * a⁻¹⁻¹ * x⁻¹ = a⁻¹ * (a * x * a⁻¹ * x⁻¹)⁻¹ * a⁻¹⁻¹ by group]
    exact Subgroup.Normal.conj_mem _ (inv_mem ha) _

theorem mem_cenM {M : Subgroup G} [M.Normal] {x u : G} :
    u ∈ cenM M x ↔ u * x * u⁻¹ * x⁻¹ ∈ M := Iff.rfl

theorem mem_cenM_of_mul {M : Subgroup G} [M.Normal] {x u w : G} (hw : w ∈ M)
    (h : u * (x * w) = x * w * u) : u ∈ cenM M x := by
  rw [mem_cenM, show u * x * u⁻¹ * x⁻¹ = x * (w * (u * w⁻¹ * u⁻¹)) * x⁻¹ by
    rw [show x * (w * (u * w⁻¹ * u⁻¹)) * x⁻¹ = x * w * u * w⁻¹ * u⁻¹ * x⁻¹ by group, ← h]
    group]
  exact Subgroup.Normal.conj_mem _
    (mul_mem hw (Subgroup.Normal.conj_mem _ (inv_mem hw) u)) x

theorem mem_cenM_mul {M : Subgroup G} [M.Normal] {x u w : G} (hw : w ∈ M)
    (h : u ∈ cenM M (x * w)) : u ∈ cenM M x := by
  rw [mem_cenM] at h ⊢
  rw [show u * x * u⁻¹ * x⁻¹ = u * (x * w) * u⁻¹ * (x * w)⁻¹ * (x * (w * (u * w⁻¹ * u⁻¹)) * x⁻¹)
    by group]
  exact mul_mem h (Subgroup.Normal.conj_mem _
    (mul_mem hw (Subgroup.Normal.conj_mem _ (inv_mem hw) u)) x)

/-- Pigeonhole for supplements. -/
theorem exists_supp_abs {ι Q' : Type} [Group Q'] [Finite Q'] (A : Subgroup G) (φ : G → Q')
    (hφ : ∀ a ∈ A, ∀ b ∈ A, φ (a * b) = φ a * φ b) (hφi : ∀ a ∈ A, φ a⁻¹ = (φ a)⁻¹)
    (L : ι → Subgroup G) (hL : ∀ i, L i ≤ A) (Ok : ι → Prop) (R : ι → ι → Prop)
    (hR : ∀ i j, R i j → ∀ h ∈ A, ∃ a ∈ L i, ∃ b ∈ L j, φ (h * a * b⁻¹) = 1)
    (hstep : ∀ s : Finset ι, (∀ i ∈ s, Ok i) → ∃ j, Ok j ∧ ∀ i ∈ s, R i j) :
    ∃ i, Ok i ∧ ∀ h ∈ A, ∃ l ∈ L i, φ l = φ h := by
  classical
  let im : ι → Set Q' := fun i => {q | ∃ l ∈ L i, φ l = q}
  have key : ∀ j : ℕ, (∃ i, Ok i ∧ ∀ h ∈ A, ∃ l ∈ L i, φ l = φ h) ∨
      ∃ s : Finset ι, s.card = j ∧ (∀ i ∈ s, Ok i) ∧ (s.image im).card = j := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨∅, by simp⟩
    | succ j ih =>
      rcases ih with h | ⟨s, hs, hok, hinj⟩
      · exact Or.inl h
      obtain ⟨i', hi', hrel⟩ := hstep s hok
      by_cases hex : ∃ i ∈ s, im i = im i'
      · obtain ⟨i, hi, he⟩ := hex
        refine Or.inl ⟨i, hok i hi, fun h hh => ?_⟩
        obtain ⟨a, ha, b, hb, hab⟩ := hR i i' (hrel i hi) h hh
        obtain ⟨b', hb', hbb⟩ : φ b ∈ im i := by rw [he]; exact ⟨b, hb, rfl⟩
        have ha' := hL i ha
        have hb2 := hL i' hb
        have hb3 := hL i hb'
        refine ⟨b' * a⁻¹, mul_mem hb' (inv_mem ha), ?_⟩
        rw [hφ _ (mul_mem hh ha') _ (inv_mem hb2), hφ _ hh _ ha', hφi _ hb2,
          mul_inv_eq_one] at hab
        rw [hφ _ hb3 _ (inv_mem ha'), hφi _ ha', hbb, ← hab, mul_inv_cancel_right]
      · push Not at hex
        refine Or.inr ⟨insert i' s, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem fun h => hex i' h rfl, hs]
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          exacts [hi', hok i hi]
        · rw [Finset.image_insert, Finset.card_insert_of_notMem, hinj]
          simpa using hex
  rcases key (Nat.card (Set Q') + 1) with h | ⟨s, -, -, hinj⟩
  · exact h
  · have := Fintype.ofFinite (Set Q')
    have := Finset.card_le_univ (s.image im)
    rw [hinj, ← Nat.card_eq_fintype_card] at this
    omega

end Grp

/-! ### Tori as subgroups -/

section Tor
variable {F : Type} [Field F] {a b : F}

theorem lin_self (z : Q F a b) : lin z z.re 1 = z := by
  rw [lin, one_smul, KernelCore.Approx.sc_add_pure]

theorem lin_mul_lin (z : Q F a b) (p q p' q' : F) :
    lin z p q * lin z p' q' = lin z (p * p' + bil z z * q * q') (p * q' + q * p') := by
  ext <;> simp [lin, bil] <;> ring

theorem qinv_lin (z : Q F a b) (p q : F) :
    qinv (lin z p q) = lin z ((nrd (lin z p q))⁻¹ * p) (-((nrd (lin z p q))⁻¹ * q)) := by
  rw [qinv]; generalize (nrd (lin z p q))⁻¹ = t
  ext <;> simp [lin] <;> ring

/-- The torus `k(z)ˣ`. -/
def tor (z : Q F a b) : Subgroup (Q F a b)ˣ where
  carrier := {u | InT z (u : Q F a b)}
  one_mem' := ⟨1, 0, by simp [lin]⟩
  mul_mem' := by
    rintro u v ⟨p, q, h⟩ ⟨p', q', h'⟩
    exact ⟨_, _, by rw [Units.val_mul, h, h', lin_mul_lin]⟩
  inv_mem' := by
    rintro u ⟨p, q, h⟩
    exact ⟨_, _, by rw [val_inv, h, qinv_lin]⟩

theorem self_mem_tor (z : (Q F a b)ˣ) : z ∈ tor (z : Q F a b) := ⟨_, _, (lin_self _).symm⟩

theorem tor_comm {z : Q F a b} {u v : (Q F a b)ˣ} (hu : u ∈ tor z) (hv : v ∈ tor z) :
    u * v = v * u := by
  obtain ⟨p, q, h⟩ := hu
  obtain ⟨p', q', h'⟩ := hv
  ext1; rw [Units.val_mul, Units.val_mul, h, h', lin_comm_lin]

theorem nrd_invU (u : (Q F a b)ˣ) : nrd ((u⁻¹ : (Q F a b)ˣ) : Q F a b) = (nrd (u : Q F a b))⁻¹ := by
  rw [val_inv, KernelCore.Algebra.nrd_qinv]

end Tor

variable {k : Type} [Field k] [FFld k] [RatF k] {E : Env k}

/-- The norm as a unit. -/
abbrev nrmU (T : E.U) : kˣ := Units.mk0 _ (nrd_unit T)

/-! ### The subgroup generated by powers -/

variable (E) in
/-- The subgroup generated by `m`-th powers of norm-one elements. -/
def pw (m : ℕ) : Subgroup E.U := Subgroup.closure {x | ∃ g ∈ E.S, g ^ m = x}

theorem pow_mem_pw {m : ℕ} {g : E.U} (hg : g ∈ E.S) : g ^ m ∈ pw E m :=
  Subgroup.subset_closure ⟨g, hg, rfl⟩

instance (m : ℕ) : (pw E m).Normal where
  conj_mem x hx c := by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [← conj_pow]; exact pow_mem_pw (conj_mem_S c hg)
    | one => simp
    | mul x y _ _ hx hy =>
      rw [show c * (x * y) * c⁻¹ = c * x * c⁻¹ * (c * y * c⁻¹) by group]; exact mul_mem hx hy
    | inv x _ hx =>
      rw [show c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ by group]; exact inv_mem hx

theorem wit_pw {m : ℕ} (hm : 0 < m) (r : ℕ) : E.Wit (pw E m) r m :=
  ⟨hm, fun _ hs _ ht => pow_mem_pw (mul_mem (mul_mem (mul_mem hs.2 ht.2) (inv_mem hs.2))
    (inv_mem ht.2))⟩

theorem tor_le_cenM {m : ℕ} {x w : E.U} (hw : w ∈ pw E m) :
    tor ((x * w : E.U) : E.D) ≤ cenM (pw E m) x :=
  fun _ hu => mem_cenM_of_mul hw (tor_comm hu (self_mem_tor _))

/-! ### Placement near `1` -/

variable (E) in
/-- `c` is close enough to `1` for its square root to lie in `H r`. -/
def Near1 (r : ℕ) (c : k) : Prop := ∀ v ∈ E.V, ‖emb v c - 1‖ ≤ ‖(2 : Kv v)‖ * E.rad r v

theorem two_pos' (v : Place k) : 0 < ‖(2 : Kv v)‖ := norm_pos_iff.2 two_ne'

theorem near1_nrd {r : ℕ} {T : E.U} (hT : T ∈ E.H r) : Near1 E r (nrd (T : E.D)) := by
  intro v hv
  have h := mem_H.1 hT v hv
  have h1 := h.re
  have h2 := h.nrd
  have hr : E.rad r v ≤ ‖(2 : Kv v)‖ :=
    (E.μ.t_anti v (show 1 ≤ r + 3 by omega)).trans (by simpa [KernelCore.Approx.Mod.t] using E.μ.two v hv)
  rw [← map_one (emb v), ← map_sub, nrd_sub_one]
  simp only [nv, map_add, map_mul, map_ofNat] at h1 h2 ⊢
  refine KernelCore.Algebra.nadd_le_of ?_ (h2.trans (mul_le_mul_of_nonneg_right hr (rad_pos r v).le))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem exists_sqrt_near1 {r : ℕ} {c : k} (hc : Near1 E r c) {v : Place k} (hv : v ∈ E.V) :
    ∃ z : Kv v, z ^ 2 = emb v c ∧ ‖z - 1‖ ≤ E.rad r v := by
  have h := hc v hv
  have h4 : ‖(1 : Kv v) ^ 2 - emb v c‖ < ‖2 * (1 : Kv v)‖ ^ 2 := by
    rw [one_pow, norm_sub_rev, mul_one, ← norm_pow, show (2 : Kv v) ^ 2 = 4 by norm_num]
    exact (h.trans (mul_le_of_le_one_left (rad_pos r v).le KernelCore.Algebra.norm_two_le)).trans_lt
      (rad_lt_four hv r)
  obtain ⟨z, hz, hz'⟩ := KernelCore.Algebra.exists_sqrt_near h4
  rw [one_pow, norm_sub_rev (1 : Kv v), mul_one, mul_comm] at hz'
  exact ⟨z, hz, le_of_mul_le_mul_left (hz'.trans h) (two_pos' v)⟩

theorem mem_H_of_bd {r : ℕ} {u : E.U}
    (h : ∀ v ∈ E.V, Bd (E.rad r v) (qmap (emb v) (u : E.D) - 1)) : u ∈ E.H r :=
  fun v hv => by change Bd _ (qmap (emb v) _); rw [map_sub, map_one]; exact h v hv

theorem eventually_near1 {r : ℕ} {v : Place k} {x : E.X.Dv v} (h : Bd (E.rad r v) (x - 1)) :
    ∀ᶠ y in 𝓝 x, Bd (E.rad r v) (y - 1) :=
  (continuous_id.sub continuous_const).continuousAt.eventually (eventually_bd (rad_pos r v) h)

/-- A norm from `k(z)` close to `1` is the norm of an element of `k(z) ∩ H r`. -/
theorem exists_tor_H {r : ℕ} {z : E.D} (hz : dsc z ≠ 0) {c : k} (hc : c ≠ 0)
    (hn : IsNorm (dsc z) c) (h1 : Near1 E r c) :
    ∃ l ∈ tor z ⊓ E.H r, nrd (l : E.D) = c := by
  obtain ⟨l, hl, hlc, hP⟩ := exists_torus_near hz hc hn
    (fun v y => Bd (E.rad r v) (y - 1)) fun v hv => by
      obtain ⟨s, hs, hs1⟩ := exists_sqrt_near1 h1 hv
      refine ⟨_, ⟨s, 0, rfl⟩, by rw [nrd_lin, hs]; ring, eventually_near1 ?_⟩
      rw [show lin (qmap (emb v) z) s 0 - 1 = sc (s - 1) by simp [lin]]
      exact KernelCore.Approx.bd_sc hs1
  exact ⟨l, ⟨hl, mem_H_of_bd hP⟩, hlc⟩

/-- **Placement.** -/
theorem exists_split {r : ℕ} {z₁ z₂ : E.D} (h₁ : dsc z₁ ≠ 0) (h₂ : dsc z₂ ≠ 0) {T : E.U}
    (hT : T ∈ E.H r) (hc : nrmU T ∈ nrms (dsc z₂) ⊔ nrms (dsc z₁)) :
    ∃ l₁ ∈ tor z₁ ⊓ E.H r, ∃ l₂ ∈ tor z₂ ⊓ E.H r, T * l₂ * l₁⁻¹ ∈ E.F r := by
  obtain ⟨m, hm, hm2, hm1, hmv⟩ := exists_binorm_near E.V h₂ hc
    (fun v => ‖(2 : Kv v)‖ * E.rad r v)
    (fun v _ => ⟨mul_pos (two_pos' v) (rad_pos r v),
      (mul_le_of_le_one_left (rad_pos r v).le KernelCore.Algebra.norm_two_le).trans (rad_le_one r v)⟩)
    fun v hv => by
      obtain ⟨s, hs, -⟩ := exists_sqrt_near1 (near1_nrd hT) hv
      exact ⟨s, 0, by rw [Units.val_mk0, ← hs]; ring⟩
  have hm' : Near1 E r m := fun v hv => by simpa [nv] using (hmv v hv).le
  have hcm : Near1 E r (nrd (T : E.D) * m) := fun v hv => by
    have a1 := near1_nrd hT v hv
    have a2 := hm' v hv
    have a3 : ‖emb v m‖ = 1 := by
      have := (a2.trans (mul_le_of_le_one_left (rad_pos r v).le
        KernelCore.Algebra.norm_two_le)).trans_lt (rad_lt_one hv r)
      simpa using KernelCore.Algebra.norm_eq_of_sub_lt (x := emb v m) (y := 1) (by simpa using this)
    rw [map_mul, show emb v (nrd (T : E.D)) * emb v m - 1 =
      (emb v (nrd (T : E.D)) - 1) * emb v m + (emb v m - 1) by ring]
    refine KernelCore.Algebra.nadd_le_of ?_ a2
    rwa [norm_mul, a3, mul_one]
  obtain ⟨l₁, hl₁, e₁⟩ := exists_tor_H h₁ (mul_ne_zero (nrd_unit T) hm) hm1 hcm
  obtain ⟨l₂, hl₂, e₂⟩ := exists_tor_H h₂ hm hm2 hm'
  refine ⟨l₁, hl₁, l₂, hl₂, mem_F.2 ⟨(E.H r).mul_mem ((E.H r).mul_mem hT hl₂.2)
    ((E.H r).inv_mem hl₁.2), ?_⟩⟩
  rw [Units.val_mul, Units.val_mul, nrd_mul, nrd_mul, nrd_invU, e₁, e₂]
  exact mul_inv_cancel₀ (mul_ne_zero (nrd_unit T) hm)

/-- Every element of `H r` is, modulo `F r`, a product centralizing `x` modulo powers. -/
theorem exists_cenM {r m : ℕ} (hm : 0 < m) (x : E.U) {T : E.U} (hT : T ∈ E.H r) :
    ∃ u ∈ cenM (pw E m) x, T * u⁻¹ ∈ E.F r := by
  have hC : ∀ c ∈ ({nrmU T} : Finset kˣ), E.Adm c := by simpa using adm_nrd hT
  obtain ⟨n₂, -, h₂, d₂, -⟩ := exists_field (wit_pw hm r) x _ hC ∅ (by simp)
  obtain ⟨n₁, -, h₁, d₁, hc⟩ := exists_field (wit_pw hm r) x _ hC {_} (by simpa using d₂)
  obtain ⟨l₁, hl₁, l₂, hl₂, hf⟩ := exists_split d₁ d₂ hT (hc _ (by simp) _ (by simp))
  exact ⟨l₁ * l₂⁻¹, mul_mem (tor_le_cenM h₁ hl₁.1) (inv_mem (tor_le_cenM h₂ hl₂.1)),
    by rwa [mul_inv_rev, inv_inv, ← mul_assoc]⟩

/-- The discriminant of `k(x n)`. -/
def dn (x n : E.U) : k := dsc ((x * n : E.U) : E.D)

/-- **Supplements.** -/
theorem exists_supp {r m : ℕ} (hm : 0 < m) {Q' : Type} [Group Q'] [Finite Q']
    (φ : E.U → Q') (hφ : ∀ a ∈ E.H r, ∀ b ∈ E.H r, φ (a * b) = φ a * φ b)
    (hφi : ∀ a ∈ E.H r, φ a⁻¹ = (φ a)⁻¹) (hφ1 : ∀ g ∈ E.F r, φ g = 1) (x : E.U) :
    ∃ n ∈ E.F r, n ∈ pw E m ∧ ∀ h ∈ E.H r, ∃ l ∈ tor ((x * n : E.U) : E.D) ⊓ E.H r,
      φ l = φ h := by
  classical
  let rep : Q' → E.U := fun q => if h : ∃ g ∈ E.H r, φ g = q then h.choose else 1
  have hrep : ∀ q, rep q ∈ E.H r := fun q => by
    simp only [rep]; split_ifs with h
    exacts [h.choose_spec.1, one_mem _]
  have hrep' : ∀ h ∈ E.H r, φ (rep (φ h)) = φ h := fun h hh => by
    have : ∃ g ∈ E.H r, φ g = φ h := ⟨h, hh, rfl⟩
    simp only [rep, dite_eq_left this]; exact this.choose_spec.2
  have := Fintype.ofFinite Q'
  let C : Finset kˣ := Finset.univ.image fun q => nrmU (rep q)
  have hC : ∀ c ∈ C, E.Adm c := fun c hc => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hc
    exact adm_nrd (hrep q)
  obtain ⟨n, hn, h⟩ := exists_supp_abs (ι := E.U) (E.H r) φ hφ hφi
    (fun n => tor ((x * n : E.U) : E.D) ⊓ E.H r) (fun _ => inf_le_right)
    (fun n => n ∈ E.F r ∧ n ∈ pw E m ∧ dn x n ≠ 0)
    (fun i j => dn x i ≠ 0 ∧ dn x j ≠ 0 ∧ ∀ c ∈ C, c ∈ nrms (dn x i) ⊔ nrms (dn x j))
    (by
      intro i j hij h hh
      have hmem : nrmU (rep (φ h)) ∈ C :=
        Finset.mem_image_of_mem (fun q => nrmU (rep q)) (Finset.mem_univ (φ h))
      obtain ⟨l₁, hl₁, l₂, hl₂, hf⟩ := exists_split hij.2.1 hij.1 (hrep (φ h)) (hij.2.2 _ hmem)
      refine ⟨l₂, hl₂, l₁, hl₁, ?_⟩
      have := hφ1 _ hf
      have a1 := (E.H r).inv_mem hl₁.2
      rwa [hφ _ ((E.H r).mul_mem (hrep _) hl₂.2) _ a1, hφ _ (hrep _) _ hl₂.2, hrep' h hh,
        ← hφ _ hh _ hl₂.2, ← hφ _ ((E.H r).mul_mem hh hl₂.2) _ a1] at this)
    (by
      intro s hs
      obtain ⟨n, hn, hn', hd, hc⟩ := exists_field (wit_pw hm r) x C hC (s.image (dn x)) (by
          intro e he
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
          exact (hs i hi).2.2)
      exact ⟨n, ⟨hn, hn', hd⟩, fun i hi => ⟨(hs i hi).2.2, hd,
        hc _ (Finset.mem_image_of_mem (dn x) hi)⟩⟩)
  exact ⟨n, hn.1, hn.2.1, h⟩

end

end Semilocal.Cr
