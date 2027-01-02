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

public import SuperApproximation.BoundedAffine.Layers

/-!
# Filling vectors across primes and commutator width of the affine model

We realize prescribed digits of vectors simultaneously at a set of primes, assemble them
into prescribed vectors modulo `p^L`, and deduce bounded commutator width.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- Every choice of `j`-th digits at the primes of `J` is realized in `B`. -/
def VFill (J : Finset ℕ) (L j : ℕ) (B : Set (gen Ω)) : Prop :=
  ∀ x : ∀ p, RVec p M.n, ∃ g ∈ B, ∀ p ∈ J, Vv M p L j g (x p)

/-- Every choice of vectors modulo `p^L` at the primes of `J` is realized in `B`. -/
def VFull (J : Finset ℕ) (L : ℕ) (B : Set (gen Ω)) : Prop :=
  ∀ t : ℕ → SVec q₀ M.n, ∃ g ∈ B, ∀ p ∈ J, g ∈ M.kH (p ^ L) ∧ Dv (p ^ L) (t p - sV M g)

variable {M} {J : Finset ℕ} {L j p : ℕ}

theorem VFill.mono {B B' : Set (gen Ω)} (h : VFill M J L j B) (hB : B ⊆ B') :
    VFill M J L j B' := fun x => let ⟨g, hg, hx⟩ := h x; ⟨g, hB hg, hx⟩

/-- Assembling the digits. -/
theorem vfull_of_vfill (hG : ∀ p ∈ J, AGood M p) {B : Set (gen Ω)}
    (h : ∀ j < L, VFill M J L j B) :
    VFull M J L {g | ∃ f : Fin L → gen Ω, (∀ i, f i ∈ B) ∧ (List.ofFn f).prod = g} := by
  intro t
  have key : ∀ i ≤ L, ∃ f : Fin i → gen Ω, (∀ k, f k ∈ B) ∧ ∀ p ∈ J,
      (List.ofFn f).prod ∈ M.kH (p ^ L) ∧ Dv (p ^ i) (t p - sV M (List.ofFn f).prod) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Fin.elim0, fun k => k.elim0, fun p _ =>
        ⟨one_mem _, by simpa using Dv.one _⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨f, hf, hf'⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨g, hg, hx⟩ := h i hi fun p => vdig p i (t p - sV M (List.ofFn f).prod)
      refine ⟨Fin.snoc f g, fun k => Fin.lastCases (by simpa using hg) (fun k => by
        simpa using hf k) k, fun p hp => ?_⟩
      have G := hG p hp
      obtain ⟨h1, h2⟩ := hf' p hp
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_singleton]
      refine ⟨mul_mem h1 (hx p hp).1, ?_⟩
      have := ((VLay.dig G.mod h2).sub G.mod (hx p hp).2).eq_zero_iff G.mod |>.2 (sub_self _)
      have h3 := dv_mulVec_sub' (Vv.dvS G hi h1) (sV M g)
      rw [← pow_succ] at h3
      rw [sV_mul]
      convert this.sub h3 using 1; abel
  obtain ⟨f, hf, hf'⟩ := key L le_rfl
  exact ⟨_, ⟨f, hf, rfl⟩, hf'⟩

/-- Correcting a cover of the Levi reduction by vectors. -/
theorem mem_kA_of_corr (G : AGood M p) {a b g : gen Ω} (ha : a⁻¹ * g ∈ M.kH (p ^ L))
    (hb : b ∈ M.kH (p ^ L)) (e : Dv (p ^ L) (sV M (a⁻¹ * g) - sV M b)) :
    (a * b)⁻¹ * g ∈ M.kA (p ^ L) := by
  rw [_root_.mul_inv_rev, mul_assoc, mem_kA M (G.pmod L), dv_sV_inv_mul_iff]
  exact ⟨mul_mem (inv_mem hb) ha, e⟩

/-! ### Width -/

/-- Products of `n` commutators. -/
def cpS {Γ : Type*} [Group Γ] (n : ℕ) : Set Γ := {g | IsCP n g}

theorem isCP_ofFn {Γ : Type*} [Group Γ] {n m : ℕ} {f : Fin n → Γ} (h : ∀ i, IsCP m (f i)) :
    IsCP (n * m) (List.ofFn f).prod := by
  induction n with
  | zero => exact ⟨fun _ => 1, fun _ => 1, by simp [cprod]⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Nat.succ_mul, add_comm]
    exact (h 0).mul (ih fun i => h i.succ)

/-- Commutator width of the vectors at one prime. -/
theorem vfull_cp (G : AGood M p) {n : ℕ} (h : Fin n → gen Ω)
    (hh : ∀ x : RVec p M.n, ∃ y : Fin n → RVec p M.n,
      ∑ k, (va M p (h k) (y k) - y k) = x) : VFull M {p} L (cpS (L * n)) := by
  intro t
  obtain ⟨_, ⟨f, hf, rfl⟩, hg⟩ := vfull_of_vfill (L := L) (B := cpS n)
    (fun r hr => (mem_singleton.1 hr) ▸ G) (fun j hj x => by
      obtain ⟨y, hy⟩ := hh (x p)
      choose u hu using fun k => G.full hj (y k)
      refine ⟨cprod h u, ⟨h, u, rfl⟩, fun r hr => ?_⟩
      obtain rfl := mem_singleton.1 hr
      exact hy ▸ Vv.ofFn_prod G hj fun k => (hu k).shift G hj _) t
  exact ⟨_, isCP_ofFn hf, hg⟩

/-- Width at one prime. -/
theorem cwidth_ka (G : AGood M p) {C n : ℕ} (hC : CWidth (M.kH (p ^ L)) C)
    (h : Fin n → gen Ω) (hh : ∀ x : RVec p M.n, ∃ y : Fin n → RVec p M.n,
      ∑ k, (va M p (h k) (y k) - y k) = x) : CWidth (M.kA (p ^ L)) (C + L * n) := by
  intro g
  obtain ⟨a, b, e⟩ := hC g
  obtain ⟨c, hc, hc'⟩ := vfull_cp G h hh fun _ => sV M ((cprod a b)⁻¹ * g)
  obtain ⟨a', b', e'⟩ := IsCP.mul ⟨a, b, rfl⟩ hc
  obtain ⟨h1, h2⟩ := hc' p (mem_singleton_self p)
  exact ⟨a', b', e' ▸ mem_kA_of_corr G e h1 h2⟩

theorem comm_mem_left {Γ : Type*} [Group Γ] {K : Subgroup Γ} [K.Normal] {a : Γ} (ha : a ∈ K)
    (b : Γ) : ⁅a, b⁆ ∈ K := by
  rw [commutatorElement_def, mul_assoc a, mul_assoc a]
  exact mul_mem ha (by simpa [mul_assoc] using Subgroup.Normal.conj_mem _ (inv_mem ha) b)

theorem dv_sV_comm' {m : ℕ} {g h : gen Ω} (hg : Dv m (sS M g - 1)) (hh : Dv m (sS M h - 1)) :
    Dv m (sV M ⁅g, h⁆) := by
  rw [sV_comm]
  refine Dv.sub (Dv.mulVec_right ?_ _) ((dv_hom_conj _ hh g).mulVec_right _)
  have := hg.sub ((dv_hom_comm _ hg hh).of_dvd (dvd_mul_right m m))
  rwa [sub_sub_sub_cancel_right] at this

namespace HSet
variable {C p₀ : ℕ} (E : HSet M C p₀ L J)
include E

/-- An element supported at one prime. -/
theorem supp {r : ℕ} (hr : r ∈ J) (g : gen Ω) :
    ∃ g', g⁻¹ * g' ∈ M.kH (r ^ L) ∧ ∀ p ∈ J, p ≠ r → g' ∈ M.kH (p ^ L) := by
  obtain ⟨g', hg'⟩ := E.crt fun p => if p = r then g else 1
  exact ⟨g', by simpa using hg' r hr, fun p hp hne => by simpa [hne] using hg' p hp⟩

variable (hG : ∀ p ∈ J, AGood M p)
include hG

/-- A digit supported at one prime. -/
theorem supp_dig {r : ℕ} (hr : r ∈ J) (hj : j < L) (x : RVec r M.n) :
    ∃ g, Vv M r L j g x ∧ ∀ p ∈ J, p ≠ r → g ∈ M.kA (p ^ L) := by
  have G := hG r hr
  have hL : 1 ≤ L := Nat.zero_lt_of_lt hj
  obtain ⟨n, h, hh⟩ := G.vshift
  choose h' eh hh' using fun k => E.supp hr (h k)
  have eva : ∀ k, va M r (h k) = va M r (h' k) := fun k => va_congr G.mod (G.le_one hL (eh k))
  -- inner commutators lie in `kH` everywhere
  have inner : ∀ x : RVec r M.n, ∃ g, Vv M r L j g x ∧ ∀ p ∈ J, p ≠ r → g ∈ M.kH (p ^ L) := by
    intro x
    obtain ⟨y, rfl⟩ := hh x
    choose u hu using fun k => G.full hj (y k)
    refine ⟨cprod h' u, Vv.ofFn_prod G hj fun k => ?_, fun p hp hne => ?_⟩
    · rw [eva]; exact (hu k).shift G hj _
    · have := kH_normal M (E.pmod hp L)
      exact list_prod_mem fun c hc => let ⟨k, e⟩ := List.mem_ofFn.1 hc
        e ▸ comm_mem_left (hh' k p hp hne) _
  obtain ⟨y, rfl⟩ := hh x
  choose u hu hu' using fun k => inner (y k)
  refine ⟨cprod h' u, Vv.ofFn_prod G hj fun k => ?_, fun p hp hne => ?_⟩
  · rw [eva]; exact (hu k).shift G hj _
  · refine list_prod_mem fun c hc => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc
    refine (_root_.Expansion.mem_kA M (E.pmod hp L) _).2 ⟨?_, ?_⟩
    · have := kH_normal M (E.pmod hp L)
      exact comm_mem_left (hh' k p hp hne) _
    · exact dv_sV_comm' (dv_sS M (E.pmod hp L) (hh' k p hp hne))
        (dv_sS M (E.pmod hp L) (hu' k p hp hne))

/-- The Chinese remainder theorem for vectors. -/
theorem vfull : VFull M J L Set.univ := by
  intro t
  obtain ⟨g, -, hg⟩ := vfull_of_vfill hG (B := Set.univ) (fun j hj x => by
    obtain ⟨u, hu⟩ := choose_on J (P := fun r u => Vv M r L j u (x r) ∧
      ∀ p ∈ J, p ≠ r → u ∈ M.kA (p ^ L)) fun r hr => E.supp_dig hG hr hj (x r)
    refine ⟨(J.toList.map u).prod, trivial, fun p hp => ?_⟩
    have G := hG p hp
    have key : ∀ l : List ℕ, l.Nodup → (∀ r ∈ l, r ∈ J) →
        Vv M p L j (l.map u).prod (if p ∈ l then x p else 0) := by
      intro l
      induction l with
      | nil => intro _ _; simpa using Vv.one G
      | cons r l ih =>
        intro hl hJ
        have ih := ih hl.of_cons fun r hr => hJ r (List.mem_cons_of_mem _ hr)
        rw [List.map_cons, List.prod_cons]
        by_cases e : r = p
        · subst e
          rw [ite_eq_right hl.notMem] at ih
          simpa using (hu r hp).1.mul G hj ih
        · obtain ⟨h1, h2⟩ := (_root_.Expansion.mem_kA M (E.pmod hp L) _).1
            ((hu r (hJ r List.mem_cons_self)).2 p hp (Ne.symm e))
          have := (Vv.of_mem G h1 (h2.of_dvd (pow_dvd_pow p hj))).mul G hj ih
          simpa [Ne.symm e] using this
    simpa [hp] using key _ J.nodup_toList fun _ h => mem_toList.1 h) t
  exact ⟨g, trivial, hg⟩

/-- The Chinese remainder theorem for the affine reduction. -/
theorem acrt (t : ℕ → gen Ω) : ∃ g, ∀ p ∈ J, (t p)⁻¹ * g ∈ M.kA (p ^ L) := by
  obtain ⟨a, ha⟩ := E.crt t
  obtain ⟨b, -, hb⟩ := E.vfull hG fun p => sV M (a⁻¹ * t p)
  exact ⟨a * b, fun p hp => inv_mul_symm (mem_kA_of_corr (hG p hp)
    (inv_mul_symm (ha p hp)) (hb p hp).1 (hb p hp).2)⟩

theorem awidth {C' : ℕ} (hC : ∀ p ∈ J, CWidth (M.kA (p ^ L)) C') :
    CWidth (M.kA (∏ p ∈ J, p ^ L)) C' := by
  intro g
  obtain ⟨ab, hab⟩ := choose_on J (P := fun p (ab : (Fin C' → gen Ω) × (Fin C' → gen Ω)) =>
    (cprod ab.1 ab.2)⁻¹ * g ∈ M.kA (p ^ L)) fun p hp =>
      let ⟨a, b, e⟩ := hC p hp g; ⟨(a, b), e⟩
  choose a ha using fun i => E.acrt hG fun p => (ab p).1 i
  choose b hb using fun i => E.acrt hG fun p => (ab p).2 i
  refine ⟨a, b, E.mem_kA.2 fun p hp => ?_⟩
  have := kA_normal M (E.pmod hp L)
  exact inv_mul_trans (inv_mul_symm (cprod_congr _ (fun i => ha i p hp) fun i => hb i p hp))
    (hab p hp)

end HSet
end Model

/-- Bounded commutator width in `H ⋉ V`. -/
theorem affCommWidth (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (hCo : CocycleC) :
    AffCommWidthC := by
  intro q₀ d Ω M L
  obtain ⟨C, p₀, H⟩ := exists_hset M hS hFa hLa L
  obtain ⟨p₁, hG⟩ := exists_agood M hLa hCo
  obtain ⟨n, p₂, h, hh⟩ := exists_vshift M
  refine ⟨C + L * n, p₀ + p₁ + p₂, fun q hq hL g => ?_⟩
  have hP : PSet q₀ (p₀ + p₁ + p₂) q.primeFactors := fun p hp =>
    ⟨(prime_of_mem_pf hq hp).1, (prime_of_mem_pf hq hp).2, (hL p hp).1⟩
  obtain ⟨_, E⟩ := H _ (hP.mono (by omega))
  have G : ∀ p ∈ q.primeFactors, AGood M p := fun p hp =>
    hG p (hP p hp).1 (hP p hp).2.1 (lt_of_le_of_lt (by omega) (hP p hp).2.2)
  obtain ⟨a, b, e⟩ := E.awidth G (fun p hp => cwidth_ka (G p hp) (E.width p hp) h
    (hh p (hP p hp).1 (hP p hp).2.1 (lt_of_le_of_lt (by omega) (hP p hp).2.2))) g
  exact ⟨_, cprod_mem_commProds a b, (afam M).mem_of_ppow hq fun p hp =>
    kA_anti M (E.pmod hp L) (pow_dvd_pow p (hL p hp).2) (E.mem_kA.1 e p hp)⟩

end

end Expansion
