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

public import SuperApproximation.BoundedAffine.Kernels

/-!
# Commutator width and independence for the Levi factor

At large primes the Levi reduction is a perfect central extension of the adjoint reduction
with kernel of bounded size. Bounded commutator width passes to such extensions, and the
Chinese remainder theorem follows by gluing the arguments of commutators.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Central extensions -/

section Central
variable {G : Type} {H : Type*} [Group G] [Group H] {n m : ℕ}

theorem isCP_one (n : ℕ) : IsCP n (1 : G) := ⟨_, _, cprod_one⟩

theorem IsCP.inv {g : G} (h : IsCP n g) : IsCP n g⁻¹ := by
  refine isCP_of_ball (inv_mem_ball ?_)
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨_, by simp, fun c hc => Or.inl (by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc; exact ⟨a i, b i, rfl⟩), rfl⟩

theorem IsCP.map {g : G} (h : IsCP n g) (f : G →* H) : IsCP n (f g) :=
  let ⟨a, b, e⟩ := h; ⟨_, _, (map_cprod f a b).symm.trans (congrArg f e)⟩

theorem IsCP.lift {f : G →* H} (hf : Function.Surjective f) {h : H} (hh : IsCP n h) :
    ∃ a b : Fin n → G, f (cprod a b) = h := by
  obtain ⟨a, b, rfl⟩ := hh
  refine ⟨Function.surjInv hf ∘ a, Function.surjInv hf ∘ b, ?_⟩
  rw [map_cprod]; simp [Function.surjInv_eq]

theorem comm_mul_central_left {z : G} (hz : z ∈ Subgroup.center G) (a b : G) :
    ⁅a * z, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_assoc a z b,
    ← Subgroup.mem_center_iff.1 hz b]
  group

theorem comm_mul_central {z w : G} (hz : z ∈ Subgroup.center G) (hw : w ∈ Subgroup.center G)
    (a b : G) : ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  rw [comm_mul_central_left hz, ← commutatorElement_inv, comm_mul_central_left hw,
    commutatorElement_inv]

/-- An increasing chain of nonempty subsets of a finite set of size at most `B` stabilizes
within `B` steps. -/
theorem exists_stable {α : Type*} [Finite α] (R : ℕ → Set α) (Z : Set α) {B : ℕ}
    (hB : Z.ncard ≤ B) (h0 : (R 0).Nonempty) (hmono : ∀ i, R i ⊆ R (i + 1))
    (hZ : ∀ i, R i ⊆ Z) : ∃ i ≤ B, R (i + 1) ⊆ R i := by
  by_contra h
  push Not at h
  have key : ∀ i ≤ B + 1, i + 1 ≤ (R i).ncard := by
    intro i
    induction i with
    | zero => exact fun _ => (Set.ncard_pos).2 h0
    | succ i ih =>
      intro hi
      have := Set.ncard_lt_ncard (ssubset_of_subset_not_subset (hmono i) (h i (by omega)))
      have := ih (by omega)
      omega
  have := (key (B + 1) le_rfl).trans ((Set.ncard_le_ncard (hZ _)).trans hB)
  omega

/-- A subset of a finite perfect group containing `1` and stable under right
multiplication by commutators is everything. -/
theorem mem_of_comm_mul [Fintype G] (hperf : commutator G = ⊤) (T : Set G) (h1 : 1 ∈ T)
    (hT : ∀ t ∈ T, ∀ a b : G, t * ⁅a, b⁆ ∈ T) (g : G) : g ∈ T := by
  have : g ∈ (Subgroup.closure (cset G)).toSubmonoid := by
    rw [closure_cset, hperf]; trivial
  rw [Subgroup.closure_toSubmonoid_of_finite] at this
  simpa using Submonoid.closure_induction_left (motive := fun g _ => ∀ t ∈ T, t * g ∈ T)
    (fun t ht => by simpa using ht)
    (fun x hx y _ ih t ht => by
      obtain ⟨a, b, rfl⟩ := hx
      rw [← mul_assoc]; exact ih _ (hT t ht a b)) this 1 h1

/-- Bounded commutator width passes to perfect central extensions of bounded kernel. -/
theorem isCP_of_central [Fintype G] (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (hperf : commutator G = ⊤) {B C : ℕ} (hB : Nat.card Z ≤ B)
    (hC : ∀ g : G, ∃ x, IsCP C x ∧ x⁻¹ * g ∈ Z) (g : G) : IsCP (C + (2 * C + 1) * B) g := by
  -- representatives of the cosets
  choose s hs hsZ using fun q : G ⧸ Z => hC q.out
  let r : G → G := fun g => s g
  have hr : ∀ g, IsCP C (r g) := fun g => hs _
  have hrZ : ∀ g, (r g)⁻¹ * g ∈ Z := fun g => by
    have := mul_mem (hsZ g) (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ Z)))
    simpa [mul_assoc] using this
  have hrr : ∀ g h, g⁻¹ * h ∈ Z → r g = r h := fun g h e => congrArg s (QuotientGroup.eq.2 e)
  have hcen : ∀ z ∈ Z, ∀ g, g * z = z * g := fun z hz g => Subgroup.mem_center_iff.1 (hZ hz) g
  -- a stable set of short elements of `Z`
  let R : ℕ → Set G := fun i => {z | z ∈ Z ∧ IsCP ((2 * C + 1) * i) z}
  have hmono : ∀ i, R i ⊆ R (i + 1) := fun i z hz =>
    ⟨hz.1, hz.2.mono (Nat.mul_le_mul_left _ (Nat.le_succ i))⟩
  obtain ⟨i, hi, hst⟩ := exists_stable R (Z : Set G) (B := B) hB
    ⟨1, one_mem _, isCP_one _⟩ hmono fun i z hz => hz.1
  have hT : ∀ y, IsCP (C + 1) y → ∀ z ∈ R i, (r (y * z))⁻¹ * (y * z) ∈ R i := by
    intro y hy z hz
    rw [← hrr y (y * z) (by simpa using hz.1), ← mul_assoc, ← hcen _ (hrZ y)]
    refine hst ⟨mul_mem hz.1 (hrZ y), ?_⟩
    rw [mul_add, mul_one]
    exact hz.2.mul (((hr y).inv.mul hy).mono (by omega))
  have hg : (r g)⁻¹ * g ∈ R i := by
    refine mem_of_comm_mul hperf {t | (r t)⁻¹ * t ∈ R i} ?_ (fun t ht a b => ?_) g
    · simpa using hT 1 (isCP_one _) 1 ⟨one_mem _, isCP_one _⟩
    · have e : t * ⁅a, b⁆ = r t * ⁅a, b⁆ * ((r t)⁻¹ * t) := by
        rw [mul_assoc (r t), hcen _ ht.1]; group
      change (r (t * ⁅a, b⁆))⁻¹ * (t * ⁅a, b⁆) ∈ R i
      rw [e]
      exact hT _ ((hr t).mul (IsCP.single a b)) _ ht
  have := (hr g).mul (hg.2.mono (Nat.mul_le_mul_left (2 * C + 1) hi))
  simpa using this

end Central

/-! ### Commutators modulo a central extension -/

section Congr
variable {Γ : Type} [Group Γ]

/-- `N / K` is central in `Γ / K`. -/
def CentralOver (N K : Subgroup Γ) : Prop := ∀ g ∈ N, ∀ h, ⁅g, h⁆ ∈ K

theorem CentralOver.congr {N K : Subgroup Γ} [K.Normal] (hc : CentralOver N K)
    {a b a' b' : Γ} (ha : a⁻¹ * a' ∈ N) (hb : b⁻¹ * b' ∈ N) : ⁅a, b⁆⁻¹ * ⁅a', b'⁆ ∈ K := by
  have cen : ∀ z ∈ N, QuotientGroup.mk' K z ∈ Subgroup.center (Γ ⧸ K) := fun z hz =>
    Subgroup.mem_center_iff.2 fun x => by
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective K x
      exact (commutatorElement_eq_one_iff_mul_comm.1 (by
        rw [← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).2 (hc z hz h))).symm
  rw [← QuotientGroup.eq]
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  rw [map_commutatorElement, map_commutatorElement, ← comm_mul_central (cen _ ha) (cen _ hb)]
  simp

theorem CentralOver.cprod_congr {N K : Subgroup Γ} [K.Normal] (hc : CentralOver N K) {n : ℕ}
    {a b a' b' : Fin n → Γ} (ha : ∀ i, (a i)⁻¹ * a' i ∈ N) (hb : ∀ i, (b i)⁻¹ * b' i ∈ N) :
    (cprod a b)⁻¹ * cprod a' b' ∈ K :=
  ofFn_congr K fun i => hc.congr (ha i) (hb i)

theorem inv_mul_trans {K : Subgroup Γ} {a b c : Γ} (h : a⁻¹ * b ∈ K) (h' : b⁻¹ * c ∈ K) :
    a⁻¹ * c ∈ K := by simpa [mul_assoc] using mul_mem h h'

theorem inv_mul_symm {K : Subgroup Γ} {a b : Γ} (h : a⁻¹ * b ∈ K) : b⁻¹ * a ∈ K := by
  simpa using inv_mem h

/-- The width lifts through a central extension, in terms of kernels. -/
theorem exists_cprod_central (Q : FQuot Γ) {N : Subgroup Γ} {B C : ℕ}
    (hc : CentralOver N Q.π.ker) (hB : Q.π.ker.relIndex N ≤ B)
    (hperf : commutator Γ ⊔ Q.π.ker = ⊤)
    (hC : ∀ g, ∃ a b : Fin C → Γ, (cprod a b)⁻¹ * g ∈ N) (g : Γ) :
    ∃ a b : Fin (C + (2 * C + 1) * B) → Γ, (cprod a b)⁻¹ * g ∈ Q.π.ker := by
  have hcen : N.map Q.π ≤ Subgroup.center Q.G := by
    rintro _ ⟨z, hz, rfl⟩
    refine Subgroup.mem_center_iff.2 fun x => ?_
    obtain ⟨h, rfl⟩ := Q.surj x
    have := hc z hz h
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
    exact this.symm
  have hp : commutator Q.G = ⊤ := by
    have := congrArg (Subgroup.map Q.π) hperf
    rwa [Subgroup.map_sup, Subgroup.map_top_of_surjective _ Q.surj,
      (Subgroup.map_eq_bot_iff _).2 le_rfl, sup_bot_eq, commutator_def,
      Subgroup.map_commutator, Subgroup.map_top_of_surjective _ Q.surj] at this
  obtain ⟨a, b, e⟩ := (isCP_of_central (B := B) (N.map Q.π) hcen hp
    (by rwa [← Subgroup.relIndex_ker]) (C := C) (fun x => by
      obtain ⟨g, rfl⟩ := Q.surj x
      obtain ⟨a, b, e⟩ := hC g
      exact ⟨_, IsCP.map ⟨a, b, rfl⟩ Q.π, _, e, by simp⟩) (Q.π g)).lift Q.surj
  exact ⟨a, b, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩

end Congr

/-! ### The Levi factor -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- Every element is a product of `C` commutators modulo `K`. -/
def CWidth {Γ : Type} [Group Γ] (K : Subgroup Γ) (C : ℕ) : Prop :=
  ∀ g, ∃ a b : Fin C → Γ, (cprod a b)⁻¹ * g ∈ K

theorem CWidth.perf {Γ : Type} [Group Γ] {K : Subgroup Γ} {C : ℕ} (h : CWidth K C) :
    commutator Γ ⊔ K = ⊤ := eq_top_iff.2 fun g _ => by
  obtain ⟨a, b, e⟩ := h g
  simpa using Subgroup.mul_mem_sup (cprod_mem_commutator a b) e

theorem not_dvd_c {p : ℕ} (h : M.c < p) : ¬ p ∣ M.c := Nat.not_dvd_of_pos_of_lt M.c_mem.1 h

/-- Commutator width of the Levi reduction modulo `p^L`. -/
theorem exists_hwidth_pow (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (L : ℕ) :
    ∃ C p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → CWidth (M.kH (p ^ L)) C := by
  obtain ⟨C, p₀, H⟩ := exists_width_pow M.toModel hS hFa hLa L
  refine ⟨C + (2 * C + 1) * M.B, max p₀ M.c, fun p hp hq hlt => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt
  have hc := not_dvd_c M h2
  have hm := pow_mem_moduli hp hq L
  have hW : CWidth (M.ker (p ^ L)) C := H p hp hq h1
  have := exists_cprod_central (hquot M (p ^ L)) (N := M.ker (p ^ L)) (B := M.B) (C := C)
  rw [(hfam M).tower_ker hm] at this
  exact this (M.central p L hp hq hc) (M.bound p L hp hq hc)
    (M.perfect p L hp hq hc hW.perf) hW

variable {M} {p₀ C L : ℕ} {J : Finset ℕ}

/-- The hypotheses on a set of primes for the Levi factor at depth `L`. -/
structure HSet (M : AffModel q₀ d Ω) (C p₀ L : ℕ) (J : Finset ℕ) : Prop where
  strong : Strong M.toModel p₀
  pset : PSet q₀ p₀ J
  big : ∀ p ∈ J, ¬ p ∣ M.c
  width : ∀ p ∈ J, CWidth (M.kH (p ^ L)) C

namespace HSet
variable (E : HSet M C p₀ L J)
include E

theorem sub {I : Finset ℕ} (h : I ⊆ J) : HSet M C p₀ L I :=
  ⟨E.strong, E.pset.sub h, fun p hp => E.big p (h hp), fun p hp => E.width p (h hp)⟩

theorem pmod {p : ℕ} (hp : p ∈ J) (j : ℕ) : p ^ j ∈ moduli q₀ :=
  pow_mem_moduli (E.pset p hp).1 (E.pset p hp).2.1 j

theorem moduli : (∏ p ∈ J, p ^ L) ∈ moduli q₀ := prod_pow_moduli E.pset L

theorem mem_kH {g : gen Ω} : g ∈ M.kH (∏ p ∈ J, p ^ L) ↔ ∀ p ∈ J, g ∈ M.kH (p ^ L) :=
  mem_prod_pow (hfam M) E.pset L g

theorem mem_kA {g : gen Ω} : g ∈ M.kA (∏ p ∈ J, p ^ L) ↔ ∀ p ∈ J, g ∈ M.kA (p ^ L) :=
  mem_prod_pow (afam M) E.pset L g

theorem central {p : ℕ} (hp : p ∈ J) : CentralOver (M.ker (p ^ L)) (M.kH (p ^ L)) :=
  M.central p L (E.pset p hp).1 (E.pset p hp).2.1 (E.big p hp)

/-- Gluing products of commutators. -/
theorem glue {n : ℕ} (a b : ℕ → Fin n → gen Ω) : ∃ a' b' : Fin n → gen Ω,
    ∀ p ∈ J, (cprod (a p) (b p))⁻¹ * cprod a' b' ∈ M.kH (p ^ L) := by
  obtain ⟨A, hA⟩ := exists_mcrt_pi M.toModel E.strong E.pset L a
  obtain ⟨B, hB⟩ := exists_mcrt_pi M.toModel E.strong E.pset L b
  refine ⟨A, B, fun p hp => ?_⟩
  have := kH_normal M (E.pmod hp L)
  exact (E.central hp).cprod_congr (hA p hp) (hB p hp)

theorem cwidth (t : ℕ → gen Ω) : ∃ a b : Fin C → gen Ω,
    ∀ p ∈ J, (cprod a b)⁻¹ * t p ∈ M.kH (p ^ L) := by
  obtain ⟨ab, hab⟩ := choose_on J (P := fun p (ab : (Fin C → gen Ω) × (Fin C → gen Ω)) =>
    (cprod ab.1 ab.2)⁻¹ * t p ∈ M.kH (p ^ L)) fun p hp =>
      let ⟨a, b, e⟩ := E.width p hp (t p); ⟨(a, b), e⟩
  obtain ⟨a, b, e⟩ := E.glue (fun p => (ab p).1) fun p => (ab p).2
  exact ⟨a, b, fun p hp => inv_mul_trans (inv_mul_symm (e p hp)) (hab p hp)⟩

/-- The Chinese remainder theorem for the Levi factor. -/
theorem crt (t : ℕ → gen Ω) : ∃ g, ∀ p ∈ J, (t p)⁻¹ * g ∈ M.kH (p ^ L) :=
  let ⟨a, b, e⟩ := E.cwidth t; ⟨_, fun p hp => inv_mul_symm (e p hp)⟩

theorem crt_pi {ι : Type*} (t : ℕ → ι → gen Ω) :
    ∃ g : ι → gen Ω, ∀ p ∈ J, ∀ i, (t p i)⁻¹ * g i ∈ M.kH (p ^ L) := by
  choose g hg using fun i => E.crt fun p => t p i
  exact ⟨g, fun p hp i => hg i p hp⟩

/-- A cover of the adjoint reduction gives a cover of the Levi reduction. -/
theorem kcovers {A : Set (gen Ω)} {C₀ : ℕ}
    (h : KCovers (M.ker (∏ p ∈ J, p ^ L)) (ball A C₀)) :
    KCovers (M.kH (∏ p ∈ J, p ^ L)) (ball A (C * (4 * C₀))) := by
  intro g
  obtain ⟨a, b, e⟩ := E.cwidth fun _ => g
  choose a' ha' ea using fun i => h (a i)
  choose b' hb' eb using fun i => h (b i)
  refine ⟨_, cprod_mem_ball ha' hb', E.mem_kH.2 fun p hp => ?_⟩
  have := kH_normal M (E.pmod hp L)
  have hk := fun x => ((mem_mker_prod_pow M.toModel E.pset L x).1 · p hp)
  exact inv_mul_trans ((E.central hp).cprod_congr (fun i => hk _ (ea i))
    fun i => hk _ (eb i)) (e p hp)

end HSet

variable (M) in
theorem exists_hset (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (L : ℕ) :
    ∃ C p₀ : ℕ, ∀ J, PSet q₀ p₀ J → ∃ p₁, HSet M C p₁ L J := by
  obtain ⟨p₁, hSt⟩ := hS q₀ d Ω M.toModel
  obtain ⟨C, p₂, H⟩ := exists_hwidth_pow M hS hFa hLa L
  refine ⟨C, max (max p₁ p₂) M.c, fun J hJ => ⟨p₁, hSt,
    hJ.mono (le_max_of_le_left (le_max_left _ _)),
    fun p hp => not_dvd_c M (max_lt_iff.1 (hJ p hp).2.2).2, fun p hp =>
    H p (hJ p hp).1 (hJ p hp).2.1 (max_lt_iff.1 (max_lt_iff.1 (hJ p hp).2.2).1).2⟩⟩

end Model

end

end Expansion
