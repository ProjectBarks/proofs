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

public import FunctionFieldKernel.Semilocal.Witness

/-!
# Placing binorm solutions near `1`, and the core lemma
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal

open KernelCore Filter Topology
open KernelCore.Algebra (Q sc coord ofCoord qinv emb qemb Bd)
open KernelCore.Approx (pure bil sqn cj Ctx nv)
open KernelCore.Approx.Ctx (At)
open KernelCore.Embed (IsNorm nrms)
open scoped commutatorElement

noncomputable section

/-! ### The quadric `N₂ = c N₁` -/

section Quad
variable {F : Type} [Field F]

/-- Coordinates `(p₁, q₁, p₂, q₂)`. -/
abbrev V4 (F : Type) := Fin 4 → F

def phi (d₁ d₂ c : F) (ξ : V4 F) : F :=
  (ξ 2 ^ 2 - d₂ * ξ 3 ^ 2) - c * (ξ 0 ^ 2 - d₁ * ξ 1 ^ 2)

def bphi (d₁ d₂ c : F) (ξ η : V4 F) : F :=
  (1 + 1) * ((ξ 2 * η 2 - d₂ * ξ 3 * η 3) - c * (ξ 0 * η 0 - d₁ * ξ 1 * η 1))

/-- Stereographic projection from `ξ₀`. -/
def proj (d₁ d₂ c : F) (ξ₀ δ : V4 F) : V4 F :=
  phi d₁ d₂ c δ • ξ₀ - bphi d₁ d₂ c ξ₀ δ • δ

/-- The projected point, normalized to have first coordinate `1`. -/
def nproj (d₁ d₂ c : F) (ξ₀ δ : V4 F) : V4 F :=
  (proj d₁ d₂ c ξ₀ δ 0)⁻¹ • proj d₁ d₂ c ξ₀ δ

variable {d₁ d₂ c : F} {ξ₀ ξ : V4 F}

theorem phi_proj (h : phi d₁ d₂ c ξ₀ = 0) (δ : V4 F) : phi d₁ d₂ c (proj d₁ d₂ c ξ₀ δ) = 0 := by
  simp only [proj, phi, bphi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination ((δ 2 ^ 2 - d₂ * δ 3 ^ 2) - c * (δ 0 ^ 2 - d₁ * δ 1 ^ 2)) ^ 2 * h

theorem phi_smul (l : F) (ξ : V4 F) : phi d₁ d₂ c (l • ξ) = l ^ 2 * phi d₁ d₂ c ξ := by
  simp only [phi, Pi.smul_apply, smul_eq_mul]; ring

theorem proj_sub (h : phi d₁ d₂ c ξ₀ = 0) (h' : phi d₁ d₂ c ξ = 0) :
    proj d₁ d₂ c ξ₀ (ξ - ξ₀) = (-bphi d₁ d₂ c ξ₀ ξ) • ξ := by
  have e1 : phi d₁ d₂ c (ξ - ξ₀) = -bphi d₁ d₂ c ξ₀ ξ := by
    simp only [phi, bphi, Pi.sub_apply] at h h' ⊢; linear_combination h + h'
  have e2 : bphi d₁ d₂ c ξ₀ (ξ - ξ₀) = bphi d₁ d₂ c ξ₀ ξ := by
    simp only [phi, bphi, Pi.sub_apply] at h ⊢; linear_combination -2 * h
  rw [proj, e1, e2]; ext i; simp; ring

theorem nproj_sub (h : phi d₁ d₂ c ξ₀ = 0) (h' : phi d₁ d₂ c ξ = 0)
    (hB : bphi d₁ d₂ c ξ₀ ξ ≠ 0) (h0 : ξ 0 ≠ 0) :
    proj d₁ d₂ c ξ₀ (ξ - ξ₀) 0 ≠ 0 ∧ nproj d₁ d₂ c ξ₀ (ξ - ξ₀) = (ξ 0)⁻¹ • ξ := by
  rw [nproj, proj_sub h h']
  refine ⟨mul_ne_zero (neg_ne_zero.2 hB) h0, ?_⟩
  rw [smul_smul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; field_simp

/-- A one-parameter family of points on the quadric. -/
def tgt (d₁ ρ τ : F) : V4 F := ![1 + d₁ * τ ^ 2, 2 * τ, ρ * (1 - d₁ * τ ^ 2), 0]

theorem phi_tgt {ρ : F} (hρ : ρ ^ 2 = c) (τ : F) : phi d₁ d₂ c (tgt d₁ ρ τ) = 0 := by
  subst hρ; simp [phi, tgt]; ring

theorem exists_tgt [NeZero (2 : F)] (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) {ρ : F} (hρ : ρ ^ 2 = c)
    (hρ0 : ρ ≠ 0) (h : phi d₁ d₂ c ξ₀ = 0) (hne : ξ₀ ≠ 0) {τ : F} (hτ : τ ≠ 0) :
    ∃ σ ∈ ({0, τ, -τ} : Set F), bphi d₁ d₂ c ξ₀ (tgt d₁ ρ σ) ≠ 0 := by
  subst hρ
  have h2ne : (1 + 1 : F) ≠ 0 := by rw [one_add_one_eq_two]; exact two_ne'
  have h4ne : (4 : F) ≠ 0 := four_ne_zero'
  by_contra hc
  push Not at hc
  have h0 := hc 0 (by simp)
  have h1 := hc τ (by simp)
  have h2 := hc (-τ) (by simp)
  simp [bphi, tgt, h2ne] at h0 h1 h2
  have hq : ξ₀ 1 = 0 := by
    have : (4 * ρ ^ 2 * d₁ * τ) * ξ₀ 1 = 0 := by linear_combination h1 - h2
    simpa [hρ0, hd₁, hτ, h4ne] using this
  have hp : ξ₀ 0 = 0 := by
    have : (4 * ρ ^ 2 * d₁ * τ ^ 2) * ξ₀ 0 = 0 := by linear_combination -h1 - h2 + (2 - 2 * d₁ * τ ^ 2) * h0
    simpa [hρ0, hd₁, hτ, h4ne] using this
  have hr : ξ₀ 2 = 0 := by
    rw [hp] at h0; simpa [hρ0, h2ne] using h0
  have hs : ξ₀ 3 = 0 := by simpa [phi, hp, hq, hr, hd₂] using h
  exact hne (by ext i; fin_cases i <;> simp [hp, hq, hr, hs])

variable {E : Type} [Field E] (f : F →+* E)

theorem map_nproj (δ : V4 F) (i : Fin 4) :
    f (nproj d₁ d₂ c ξ₀ δ i) = nproj (f d₁) (f d₂) (f c) (f ∘ ξ₀) (f ∘ δ) i := by
  simp [nproj, proj, phi, bphi]

theorem map_proj (δ : V4 F) (i : Fin 4) :
    f (proj d₁ d₂ c ξ₀ δ i) = proj (f d₁) (f d₂) (f c) (f ∘ ξ₀) (f ∘ δ) i := by
  simp [proj, phi, bphi]

end Quad

section Loc
variable {F : Type} [NormedField F] [IsUltrametricDist F] [NeZero (2 : F)] {a b d₁ d₂ c : F}
  {ξ₀ : V4 F}

/-- The normalized point gives elements near `1`. -/
def Good (y₁ y₂ : Q F a b) (t : ℝ) (ξ : V4 F) : Prop :=
  Bd t (lin y₁ (ξ 0) (ξ 1) - 1) ∧ Bd t (lin y₂ (ξ 2) (ξ 3) - 1)

def Goodδ (y₁ y₂ : Q F a b) (c : F) (ξ₀ : V4 F) (t : ℝ) (δ : V4 F) : Prop :=
  proj (bil y₁ y₁) (bil y₂ y₂) c ξ₀ δ 0 ≠ 0 ∧ Good y₁ y₂ t (nproj (bil y₁ y₁) (bil y₂ y₂) c ξ₀ δ)

theorem continuous_proj (i : Fin 4) : Continuous fun δ : V4 F => proj d₁ d₂ c ξ₀ δ i := by
  simp only [proj, phi, bphi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; fun_prop

theorem exists_goodδ {y₁ y₂ : Q F a b} (hd₁ : bil y₁ y₁ ≠ 0) (hd₂ : bil y₂ y₂ ≠ 0) {ρ : F}
    (hρ : ρ ^ 2 = c) (hρ0 : ρ ≠ 0) (h : phi (bil y₁ y₁) (bil y₂ y₂) c ξ₀ = 0) (hne : ξ₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hρt : ‖ρ - 1‖ ≤ t) {w : F} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    ∃ δ, ∀ᶠ δ' in 𝓝 δ, Goodδ y₁ y₂ c ξ₀ t δ' := by
  set d₁ := bil y₁ y₁
  have hct : ∀ i, Continuous fun τ : F => tgt d₁ ρ τ i := fun i => by
    fin_cases i <;> simp [tgt] <;> fun_prop
  have h00 : tgt d₁ ρ 0 0 ≠ 0 := by simp [tgt]
  let G : V4 F → Q F a b × Q F a b := fun ξ => (lin y₁ (ξ 0) (ξ 1) - 1, lin y₂ (ξ 2) (ξ 3) - 1)
  have hG : Continuous G := by simp only [G]; fun_prop
  have hgood : ∀ ξ, Good y₁ y₂ t ξ → ∀ᶠ ξ' in 𝓝 ξ, Good y₁ y₂ t ξ' := fun ξ hξ =>
    ((hG.fst.continuousAt (x := ξ)).eventually (eventually_bd ht hξ.1)).and
      ((hG.snd.continuousAt (x := ξ)).eventually (eventually_bd ht hξ.2))
  have hn : ContinuousAt (fun τ : F => (tgt d₁ ρ τ 0)⁻¹ • tgt d₁ ρ τ) 0 :=
    ((hct 0).continuousAt.inv₀ h00).smul (continuous_pi hct).continuousAt
  have hg0 : Good y₁ y₂ t ((tgt d₁ ρ 0 0)⁻¹ • tgt d₁ ρ 0) := by
    refine ⟨?_, ?_⟩
    · have : lin y₁ (((tgt d₁ ρ 0 0)⁻¹ • tgt d₁ ρ 0) 0) (((tgt d₁ ρ 0 0)⁻¹ • tgt d₁ ρ 0) 1) - 1
          = 0 := by simp [tgt, lin]
      rw [this]; exact KernelCore.Algebra.bd_zero ht.le
    · have : lin y₂ (((tgt d₁ ρ 0 0)⁻¹ • tgt d₁ ρ 0) 2) (((tgt d₁ ρ 0 0)⁻¹ • tgt d₁ ρ 0) 3) - 1
          = sc (ρ - 1) := by simp [tgt, lin]
      rw [this]; exact KernelCore.Approx.bd_sc hρt
  have hev : ∀ᶠ τ in 𝓝 (0 : F), tgt d₁ ρ τ 0 ≠ 0 ∧
      Good y₁ y₂ t ((tgt d₁ ρ τ 0)⁻¹ • tgt d₁ ρ τ) :=
    ((hct 0).continuousAt.eventually_ne h00).and (hn.eventually (hgood _ hg0))
  have hev2 : ∀ᶠ τ in 𝓝 (0 : F), tgt d₁ ρ (-τ) 0 ≠ 0 ∧
      Good y₁ y₂ t ((tgt d₁ ρ (-τ) 0)⁻¹ • tgt d₁ ρ (-τ)) :=
    (continuous_neg.tendsto' (0 : F) 0 neg_zero).eventually hev
  obtain ⟨j, hj1, hj2⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).eventually
    (hev.and hev2)).exists
  obtain ⟨σ, hσ, hB⟩ := exists_tgt hd₁ hd₂ hρ hρ0 h hne (pow_ne_zero j hw0)
  have hσg : tgt d₁ ρ σ 0 ≠ 0 ∧ Good y₁ y₂ t ((tgt d₁ ρ σ 0)⁻¹ • tgt d₁ ρ σ) := by
    rcases hσ with rfl | rfl | rfl
    exacts [hev.self_of_nhds, hj1, hj2]
  obtain ⟨hp, he⟩ := nproj_sub h (phi_tgt hρ σ) hB hσg.1
  refine ⟨tgt d₁ ρ σ - ξ₀, ?_⟩
  have hc : ContinuousAt (nproj d₁ (bil y₂ y₂) c ξ₀) (tgt d₁ ρ σ - ξ₀) :=
    ((continuous_proj 0).continuousAt.inv₀ hp).smul (continuous_pi continuous_proj).continuousAt
  exact ((continuous_proj 0).continuousAt.eventually_ne hp).and
    (hc.eventually (hgood _ (he ▸ hσg.2)))

end Loc

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- Weak approximation in `k⁴`. -/
theorem weak4 (V : Finset (Place k)) (P : ∀ v, V4 (Kv v) → Prop)
    (h : ∀ v ∈ V, ∃ x, ∀ᶠ y in 𝓝 x, P v y) : ∃ y : V4 k, ∀ v ∈ V, P v (emb v ∘ y) := by
  obtain ⟨y, hy, -⟩ := mixedD (a := (0 : k)) (b := 0) V (fun v y => P v (coord y))
    (fun _ _ => True) (fun v hv => by
      obtain ⟨x, hx⟩ := h v hv
      exact ⟨ofCoord x, continuous_coord.continuousAt.eventually (p := P v) (by rwa [show coord (ofCoord x : Q (Kv v) _ _) = x from funext (KernelCore.Algebra.coord_ofCoord x)])⟩)
    fun _ => ⟨0, Eventually.of_forall fun _ => trivial⟩
  exact ⟨coord y, fun v hv => by
    rw [show emb v ∘ coord y = coord (qmap (emb v) y) from
      funext fun i => (KernelCore.Algebra.coord_qmap _ _ _).symm]; exact hy v hv⟩

/-! ### Group-theoretic helpers -/

section Grp
variable {G : Type} [Group G]

/-- `A` normalizes `N`. -/
def Nrm (A N : Subgroup G) : Prop := ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N

theorem Nrm.mono {A B N : Subgroup G} (h : Nrm A N) (hB : B ≤ A) : Nrm B N :=
  fun a ha => h a (hB ha)

theorem Nrm.conj' {A N : Subgroup G} (h : Nrm A N) {a n : G} (ha : a ∈ A) (hn : n ∈ N) :
    a⁻¹ * n * a ∈ N := by simpa using h a⁻¹ (inv_mem ha) n hn

theorem comm_mul_left (a b x : G) : ⁅a * b, x⁆ = a * ⁅b, x⁆ * a⁻¹ * ⁅a, x⁆ := by
  simp only [commutatorElement_def]; group

theorem comm_mul_right (a x y : G) : ⁅a, x * y⁆ = ⁅a, x⁆ * (x * ⁅a, y⁆ * x⁻¹) := by
  simp only [commutatorElement_def]; group

theorem comm_inv_left (a x : G) : ⁅a⁻¹, x⁆ = a⁻¹ * ⁅a, x⁆⁻¹ * a := by
  simp only [commutatorElement_def]; group

/-- The centralizer of `x` modulo `N` inside `A`. -/
def cen (A N : Subgroup G) (hA : Nrm A N) (x : G) : Subgroup G where
  carrier := {a | a ∈ A ∧ ⁅a, x⁆ ∈ N}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [comm_mul_left]; exact mul_mem (hA a ha.1 _ hb.2) ha.2⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    rw [comm_inv_left]; exact hA.conj' ha.1 (inv_mem ha.2)⟩

theorem comm_mem_of_commute {N : Subgroup G} {a x : G} (h : Commute a x) : ⁅a, x⁆ ∈ N := by
  rw [commutatorElement_eq_one_iff_commute.2 h]; exact one_mem _

theorem comm_mem_left {A N : Subgroup G} (hA : Nrm A N) {n x : G} (hn : n ∈ N) (hx : x ∈ A) :
    ⁅n, x⁆ ∈ N := by
  rw [show ⁅n, x⁆ = n * (x * n⁻¹ * x⁻¹) by rw [commutatorElement_def]; group]
  exact mul_mem hn (hA x hx _ (inv_mem hn))

theorem comm_mem_right {A N : Subgroup G} (hA : Nrm A N) {n x : G} (hn : n ∈ N) (hx : x ∈ A) :
    ⁅x, n⁆ ∈ N := by
  rw [← commutatorElement_inv]; exact inv_mem (comm_mem_left hA hn hx)

/-- `u` commuting with `x * n` centralizes `x` modulo `N`. -/
theorem comm_mem_of_commute_mul {A N : Subgroup G} (hA : Nrm A N) {u x n : G} (hu : u ∈ A)
    (hx : x ∈ A) (hn : n ∈ N) (h : Commute u (x * n)) : ⁅u, x⁆ ∈ N := by
  have h1 : ⁅u, x * n⁆ ∈ N := comm_mem_of_commute h
  rw [comm_mul_right] at h1
  exact (Subgroup.mul_mem_cancel_right N (hA x hx _ (comm_mem_right hA hn hu))).1 h1

/-- If `⁅a⁻¹ * b, x⁆ ∈ N` then `⁅a, x⁆ ≡ ⁅b, x⁆`. -/
theorem comm_congr {A N : Subgroup G} (hA : Nrm A N) {a b x : G} (ha : a ∈ A) (hx : x ∈ A)
    (hb : ⁅a⁻¹ * b, x⁆ ∈ N) : ⁅b, x⁆⁻¹ * ⁅a, x⁆ ∈ N := by
  have e : ⁅b, x⁆ = a * ⁅a⁻¹ * b, x⁆ * a⁻¹ * ⁅a, x⁆ := by
    rw [← comm_mul_left, mul_inv_cancel_left]
  rw [e, show ∀ p q : G, (p * q)⁻¹ * q = q⁻¹ * p⁻¹ * q from fun p q => by group]
  exact hA.conj' (mul_mem (mul_mem (mul_mem ha hx) (inv_mem ha)) (inv_mem hx))
    (inv_mem (hA a ha _ hb))

end Grp

namespace Env
variable {E : Env k}

theorem commute_lin {y : E.U} {p q : k} (h : nrd (lin (y : E.D) p q) ≠ 0) :
    Commute (toU (lin (y : E.D) p q)) y :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, val_toU h, lin_comm])

theorem lin_mem_H {r : ℕ} {y : E.D} {p q : k} (h : nrd (lin y p q) ≠ 0)
    (h' : ∀ v ∈ E.V, Bd (E.rad r v) (lin (qmap (emb v) y) (emb v p) (emb v q) - 1)) :
    toU (lin y p q) ∈ E.H r :=
  toU_mem_H h fun v hv => by
    change Bd _ (qmap (emb v) _); rw [map_sub, map_one, map_lin]; exact h' v hv

/-- **Placement.** If `nrd T` is a product of norms from `k(y₁)` and `k(y₂)`, it is one
with factors near `1`. -/
theorem place {r : ℕ} {y₁ y₂ T : E.U} (h₁ : dsc (y₁ : E.D) ≠ 0) (h₂ : dsc (y₂ : E.D) ≠ 0)
    (hT : T ∈ E.H (r + 1))
    (hc : Units.mk0 _ (nrd_unit T) ∈ nrms (dsc (y₁ : E.D)) ⊔ nrms (dsc (y₂ : E.D))) :
    ∃ u₁ ∈ E.H r, ∃ u₂ ∈ E.H r, Commute u₁ y₁ ∧ Commute u₂ y₂ ∧ T * (u₁ * u₂⁻¹) ∈ E.S := by
  set c := nrd (T : E.D)
  set d₁ := dsc (y₁ : E.D)
  set d₂ := dsc (y₂ : E.D)
  obtain ⟨μ, ⟨p₁, q₁, e1⟩, p₂, q₂, e2⟩ := KernelCore.Embed.mem_sup_nrms.1 hc
  let ξ₀ : V4 k := ![p₁, q₁, p₂, q₂]
  have hξ : phi d₁ d₂ c ξ₀ = 0 := by
    simp only [Units.val_mul, Units.val_mk0] at e2
    change _ = _ at e2
    simp [phi, ξ₀]; rw [← e1, ← e2]; ring
  have hξ0 : ξ₀ ≠ 0 := fun h => μ.ne_zero (by
    have : p₁ = 0 := congrFun h 0
    have : q₁ = 0 := congrFun h 1
    simp_all)
  obtain ⟨ξ, hφ, hz, hδ⟩ : ∃ ξ : V4 k, phi d₁ d₂ c ξ = 0 ∧ ξ 0 ^ 2 - d₁ * ξ 1 ^ 2 ≠ 0 ∧
      ∀ v ∈ E.V, Good (qmap (emb v) (y₁ : E.D)) (qmap (emb v) y₂) (E.rad r v) (emb v ∘ ξ) := by
    rcases E.V.eq_empty_or_nonempty with hV | ⟨v0, hv0⟩
    · exact ⟨ξ₀, hξ, by simpa [ξ₀, ← e1] using μ.ne_zero, by simp [hV]⟩
    obtain ⟨δ, hδ⟩ := weak4 E.V (fun v => Goodδ (qmap (emb v) (y₁ : E.D)) (qmap (emb v) y₂)
      (emb v c) (emb v ∘ ξ₀) (E.rad r v)) fun v hv => by
      obtain ⟨ρ, hρ, hρt⟩ := exists_sqrt_H hT hv
      have h2 : 0 < ‖(2 : Kv v)‖ := by rw [KernelCore.Approx.nv_two]; exact one_pos
      refine exists_goodδ (by rw [map_bil]; exact (map_ne_zero _).2 h₁)
        (by rw [map_bil]; exact (map_ne_zero _).2 h₂) hρ
        (fun h => nrd_unit T ((map_eq_zero (emb v)).1 (show emb v c = 0 by rw [← hρ, h]; simp)))
        ?_ (fun h => hξ0 (funext fun i => (map_eq_zero (emb v)).1 (congrFun h i))) (rad_pos r v)
        (le_of_mul_le_mul_right (hρt.trans (rad_succ_le_two hv r)) h2)
        (KernelCore.Algebra.pi_ne_zero v) (KernelCore.Algebra.norm_pi_lt v)
      have := congrArg (emb v) hξ; simpa [phi, d₁, d₂] using this
    have hp : proj d₁ d₂ c ξ₀ δ 0 ≠ 0 := fun h => (hδ v0 hv0).1 (by
      rw [map_bil, map_bil, ← map_proj, h, map_zero])
    refine ⟨nproj d₁ d₂ c ξ₀ δ, by rw [nproj, phi_smul, phi_proj hξ, mul_zero], fun h => ?_,
      fun v hv => ?_⟩
    · have e : nproj d₁ d₂ c ξ₀ δ 0 = 1 := inv_mul_cancel₀ hp
      rw [e] at h
      exact nrd_ne (x := lin (y₁ : E.D) 1 (nproj d₁ d₂ c ξ₀ δ 1))
        (fun h0 => one_ne_zero (α := k) (by simpa using congrArg QuaternionAlgebra.re h0))
        (by rwa [nrd_lin])
    · have := (hδ v hv).2
      rw [map_bil, map_bil] at this
      rwa [show emb v ∘ nproj d₁ d₂ c ξ₀ δ = _ from funext fun i => map_nproj (emb v) δ i]
  simp only [phi] at hφ
  have hc0 : c ≠ 0 := nrd_unit T
  generalize hz' : ξ 0 ^ 2 - d₁ * ξ 1 ^ 2 = z at hz hφ
  have n1 : nrd (lin (y₁ : E.D) (ξ 0) (ξ 1)) = z := by rw [nrd_lin, ← hz']
  have n2 : nrd (lin (y₂ : E.D) (ξ 2) (ξ 3)) = c * z := by rw [nrd_lin]; exact sub_eq_zero.1 hφ
  have n1' : nrd (lin (y₁ : E.D) (ξ 0) (ξ 1)) ≠ 0 := n1 ▸ hz
  have n2' : nrd (lin (y₂ : E.D) (ξ 2) (ξ 3)) ≠ 0 := n2 ▸ mul_ne_zero hc0 hz
  refine ⟨_, lin_mem_H n1' fun v hv => (hδ v hv).1, _, lin_mem_H n2' fun v hv => (hδ v hv).2,
    commute_lin n1', commute_lin n2', ?_⟩
  rw [mem_S, Units.val_mul, Units.val_mul, val_inv, val_toU n1', val_toU n2', nrd_mul, nrd_mul,
    KernelCore.Algebra.nrd_qinv, n1, n2]
  change c * _ = 1
  field_simp

/-- The norm as a unit. -/
abbrev nU (T : E.U) : kˣ := Units.mk0 _ (nrd_unit T)

/-- **Core lemma.** Modulo any subgroup containing the centralizers in `H r` of the
`x * n`, `n ∈ N`, every `T ∈ H (r + 1)` is congruent to an element of `F r`. -/
theorem core {N : Subgroup E.U} {r m : ℕ} (hN : E.Wit N r m) (x : E.U) {T : E.U}
    (hT : T ∈ E.H (r + 1)) (M : Subgroup E.U)
    (hM : ∀ n ∈ E.F r, n ∈ N → ∀ u ∈ E.H r, Commute u (x * n) → u ∈ M) :
    ∃ h ∈ E.F r, T⁻¹ * h ∈ M := by
  have hC : ∀ c ∈ ({nU T} : Finset kˣ), E.Adm c := by simpa [nU] using adm_nrd hT
  obtain ⟨n₁, h₁, h₁N, d₁, -⟩ := exists_field hN x _ hC ∅ (by simp)
  obtain ⟨n₂, h₂, h₂N, d₂, hc⟩ := exists_field hN x _ hC {_} (by simpa using d₁)
  obtain ⟨u₁, hu₁, u₂, hu₂, c₁, c₂, hS⟩ := place d₁ d₂ hT (hc _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _))
  have hM' : u₁ * u₂⁻¹ ∈ M := mul_mem (hM n₁ h₁ h₁N u₁ hu₁ c₁) (inv_mem (hM n₂ h₂ h₂N u₂ hu₂ c₂))
  exact ⟨_, ⟨(E.H r).mul_mem (H_anti r.le_succ hT) ((E.H r).mul_mem hu₁ ((E.H r).inv_mem hu₂)), hS⟩, by simpa using hM'⟩

/-- **Core lemma for commutators.** -/
theorem core_comm {N : Subgroup E.U} {r m : ℕ} (hN : E.Wit N r m) (hA : Nrm (E.H r) N)
    {x T : E.U} (hx : x ∈ E.H r) (hT : T ∈ E.H (r + 1)) :
    ∃ h ∈ E.F r, ⁅h, x⁆⁻¹ * ⁅T, x⁆ ∈ N := by
  obtain ⟨h, hh, hc⟩ := core hN x hT (cen _ N hA x) fun n _ hn u hu hc =>
    ⟨hu, comm_mem_of_commute_mul hA hu hx hn hc⟩
  exact ⟨h, hh, comm_congr hA (H_anti r.le_succ hT) hx hc.2⟩

end Env

end

end Semilocal
