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

public import SuperApproximation.Shared.PerfectOpenness
public import SuperApproximation.Product.Ultraproduct
public import SuperApproximation.Perfect.Fill
public import SuperApproximation.Perfect.Group
public import SuperApproximation.Setup.Setup

/-!
# Logarithms and lifts in the given embedding
-/

@[expose] public section

set_option linter.all false

open Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_sub sc_nat dp_plog dp_pexp deep_iff sc_sc_neg)
open Calculus.Ad
open ProductTheory (ev MVan mdir)

namespace ModelSetup.PO

noncomputable section

variable {d : ℕ}

/-! ### Logarithms lie in the Lie algebra -/

/-- The complement of the projection onto `lieQ Γ`. -/
def offL (Γ : Subgroup (GL (Fin d) ℚ)) : QMat d →ₗ[ℚ] QMat d := LinearMap.id - pj (lieQ Γ)

theorem bnd_offL (Γ : Subgroup (GL (Fin d) ℚ)) : Bnd fun c p _ => ∀ (a : ℤ), ∀ g ∈ Γ, 0 ≤ a →
    Dp a (tp p (g : QMat d) - 1) → Dp (a + a - c) (mmQ (offL Γ) (tp p (g : QMat d) - 1)) := by
  have : ∀ i j, ∃ f : QPoly d, MVan (mq Γ) f ∧ ∀ u, mdir 1 u f = offL Γ u i j := fun i j =>
    exists_dQ (entryLinearMap ℚ ℚ i j ∘ₗ offL Γ) fun x hx => by simp [offL, pj_fix hx]
  choose F hF using this
  refine (Bnd.all fun i => Bnd.all fun j => bnd_taylor (F i j)).imp fun c p _ h a g hg ha hU => ?_
  intro i j
  have hd : dL (F i j) (tp p (g : QMat d) - 1) = mmQ (offL Γ) (tp p (g : QMat d) - 1) i j :=
    mat_ind (dL (F i j)) (entryLinearMap ℚ_[p] ℚ_[p] i j ∘ₗ mmQ (offL Γ)) (fun x => by
      rw [dL_apply, dP_tp, (hF i j).2]; simp) _
  have h2 := ((h i j).2 a _ ha hU).2
  have h0 : ev (1 : QMat d) (F i j) = 0 := mvan_mq.1 (hF i j).1 1 Γ.one_mem
  rw [add_sub_cancel, evP_tp, evP_one, mvan_mq.1 (hF i j).1 g hg, h0, ← dL_apply, hd] at h2
  rw [Rat.cast_zero, sub_zero, zero_sub] at h2
  exact (neg_neg (_ : ℚ_[p])).subst (motive := Ds _) h2.neg

variable (p : ℕ) [hp : Fact p.Prime] (Γ : Subgroup (GL (Fin d) ℚ)) in
/-- The given embedding over `ℚ_p`. -/
abbrev oRep : Γ →* PMat p d := pRep Γ.subtype p

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Subgroup (GL (Fin d) ℚ)}

theorem off_zero {G : Type} [Group G] (f : G →* PMat p d) (F : PMat p d →ₗ[ℚ_[p]] PMat p d)
    {c c' : ℕ} (h1 : ∀ (a : ℤ) (g : G), 0 ≤ a → Dp a (f g - 1) → Dp (a + a - c) (F (f g - 1)))
    (h2 : ∀ i x, Dp i x → Dp (i - c') (F x)) {g : G} (hg : Dp 2 (f g - 1)) : F (plog (f g)) = 0 :=
  eq_zero_of_sc (c + c') fun k => by
    obtain ⟨u1, u2⟩ := Cmp.pow_sc f hg k
    have e1 := h1 (k + 2) _ (by omega) u1
    have f1 := h2 _ _ u2
    rw [map_sub, sc_map] at f1
    have := (e1.mono (j := k + k - (c + c')) (by omega)).sub (f1.mono (by omega))
    rwa [sub_sub_cancel] at this

theorem mmQ_offL (x : PMat p d) : mmQ (offL Γ) x = x - mmQ (pj (lieQ Γ)) x :=
  mat_ind (p := p) (mmQ (offL Γ)) (LinearMap.id - mmQ (pj (lieQ Γ))) (fun y => by
    simp [offL]) x

/-- Logarithms of deep elements lie in the Lie algebra. -/
theorem lg_mem {g : Γ} (hg : Dg (oRep p Γ) 2 g) : lg (oRep p Γ) g ∈ sp p (lieQ Γ) := by
  obtain ⟨c, h1⟩ := (bnd_offL Γ).get p
  obtain ⟨c', h2⟩ := (bnd_mmQ (offL Γ)).get p
  have h0 := off_zero (oRep p Γ) (mmQ (offL Γ)) (fun a g => h1 a _ g.2) h2 hg
  rw [mmQ_offL] at h0
  exact mem_sp_iff.2 (sub_eq_zero.1 h0).symm

/-! ### The model -/

variable {q₀ : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω} {π : QMat d →ₗ[ℚ] QVec M.𝔤.D}

theorem radSys (Q : QuotLink M π) : RadSys (gen Ω) M.𝔤 π where
  conn := Q.conn
  surj := Q.surj
  lie := Q.lie
  ad g hg x hx y hy e := by
    rw [Q.ad ⟨g, hg⟩ x hx, Q.ad ⟨g, hg⟩ y hy, e]
  nil := Q.nil

theorem oInt (M : Model q₀ d Ω) (g : gen Ω) : InGL q₀ ((gen Ω).subtype g) := Expansion.gen_le M.valid.2.1 g.2

/-- The congruence kernels in the given embedding. -/
abbrev kO (M : Model q₀ d Ω) : ℕ → Subgroup (gen Ω) := kfam (gen Ω).subtype (oInt M)

theorem mem_kO (hq : ¬ p ∣ q₀) {n : ℕ} {g : gen Ω} : g ∈ kO M (p ^ n) ↔ Dg (oRep p (gen Ω)) n g :=
  mem_kfam_pow _ _ hq n g

theorem rep (M : Model q₀ d Ω) (hq : ¬ p ∣ q₀) : Rep (oRep p (gen Ω)) (sp p (lieQ (gen Ω))) :=
  ⟨dp_pRep _ (oInt M) hq, fun _ => lg_mem, fun _ hx _ hy => br_sp (fun _ ha _ hb => brQ_mem ha hb) hx hy⟩

theorem lg_link (Q : QuotLink M π) (hq : ¬ p ∣ q₀) {g : gen Ω} (h1 : Dg (oRep p (gen Ω)) 16 g)
    (h2 : DpG p M 16 g) : lgP p M g = adq p M.𝔤 (mvQ π (lg (oRep p (gen Ω)) g)) :=
  Q.log p hq g (deep_iff.2 h1) (deep_iff.2 h2)

/-- Some power of bounded valuation makes every element deep. -/
theorem exists_exp (M : Model q₀ d Ω) (hq : ¬ p ∣ q₀) : ∃ N : ℕ, 0 < N ∧ Ds (-(d ^ 2 : ℕ)) (N : ℚ_[p])⁻¹ ∧
    ∀ (g : gen Ω) (n : ℕ), Dg (oRep p (gen Ω)) n ((g ^ N) ^ p ^ n) := by
  have hm := Expansion.prime_mem_moduli hp.out hq
  have hF := fam_kfam (gen Ω).subtype (oInt M)
  have := hF.fin _ hm
  have := hF.normal _ hm
  have hN : (kO M p).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hv : ¬ Ds ((d ^ 2 : ℕ) + 1) ((kO M p).index : ℚ_[p]) := fun h => by
    have h1 : ((p ^ (d ^ 2 + 1) : ℕ) : ℤ) ∣ ((kO M p).index : ℤ) :=
      (Ds.int_iff (d ^ 2 + 1) _).1 (by exact_mod_cast h)
    have h2 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Int.natCast_dvd_natCast.1 h1)).trans
      (hF.size _ hm)
    exact absurd h2 (not_le.2 (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)))
  exact ⟨_, Nat.pos_of_ne_zero hN, Ds.inv hv, fun g n =>
    (mem_kO (M := M) hq).1 (pow_mem_kfam _ (oInt M) hp.out hq (Subgroup.pow_index_mem (kO M p) g) n)⟩

/-- `OpenC` at one prime for a multiple of a basis vector. -/
theorem exists_open {c : ℕ} (hc : 0 < c) (hO : ∀ q ∈ moduli q₀, ∀ x : QVec M.𝔤.D, IntV x →
    (∀ p ∈ q.primeFactors, ∀ i, DvdS q₀ (p ^ (16 + c.factorization p)) (x i)) →
    ∃ g : gen Ω, ∀ (p : ℕ) [Fact p.Prime], p ∣ q →
      Deep (q.factorization p) (toP p (M.A g) - pexp (toP p (M.𝔤.ad x))))
    (hq : ¬ p ∣ q₀) (i : Fin M.𝔤.D) (T : ℕ) (hT : 16 ≤ T) :
    ∃ g : gen Ω, DpG p M 16 g ∧
      Dp T (lgP p M g - adq p M.𝔤 ((p : ℚ_[p]) ^ (16 + c) • Pi.single i 1)) := by
  have hcp : c.factorization p ≤ c := (Nat.factorization_lt p hc.ne').le
  let n : Fin M.𝔤.D → ℕ := fun j => if j = i then p ^ (16 + c) else 0
  obtain ⟨g, hg⟩ := hO _ (pow_mem_moduli hp.out hq T) _ (intV_nat n) fun s hs j => by
    rw [Nat.primeFactors_prime_pow (by omega) hp.out, mem_singleton] at hs
    subst hs
    refine ⟨if j = i then ((s ^ (c - c.factorization s) : ℕ) : ℚ) else 0, ⟨0, ?_⟩, ?_⟩
    · split_ifs <;> simp
    · simp only [n]; split_ifs
      · rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
      · simp
  have h1 := deep_iff.1 (hg p (dvd_pow_self p (by omega)))
  rw [Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same] at h1
  change Dp T (gP p M g - pexp (tp p (M.𝔤.ad _))) at h1
  have ey : vp p (fun a => (n a : ℚ)) = (p : ℚ_[p]) ^ (16 + c) • Pi.single i 1 := by
    ext j; by_cases h : j = i <;> simp [n, h]
  rw [← adq_vp, ey] at h1
  have hay : Dp 16 (adq p M.𝔤 ((p : ℚ_[p]) ^ (16 + c) • Pi.single i 1)) := dp_adq fun j => by
    by_cases h : j = i
    · simpa [h] using (ds_pow (p := p) (16 + c)).mono (j := 16) (by omega)
    · simpa [h] using Ds.zero (p := p) 16
  have hG : DpG p M 16 g := by
    have := (h1.mono (j := 16) (by omega)).add (dp_pexp (by omega) hay)
    rwa [sub_add_sub_cancel] at this
  refine ⟨g, hG, ?_⟩
  have := Calculus.dp_plog_sub hG.two ((dp_pexp (by omega) hay).mono (by omega)) h1
  rwa [Calculus.plog_pexp (hay.mono (by omega))] at this

/-- The arithmetic of the lifting step. -/
theorem lift_aux {𝔤 : LieModel} {b E k m m' N : ℕ} (hN : 0 < N)
    (hk : ∀ (i : ℤ) x, Dp i x → Dv (i - k) (unq p 𝔤 x))
    (hr : Ds 0 ((p : ℚ_[p]) ^ m * (N : ℚ_[p])⁻¹)) {v w : PVec p 𝔤.D} {Y : PMat p 𝔤.D}
    (hY : Dp (E + k : ℕ) (Y - adq p 𝔤 ((p : ℚ_[p]) ^ m' • w)))
    (hv : (p : ℚ_[p]) ^ (b : ℤ) • adq p 𝔤 v = (p : ℚ_[p]) ^ b • (N : ℚ_[p]) • Y) :
    Dv E (((p : ℚ_[p]) ^ m * (N : ℚ_[p])⁻¹) • v - (p : ℚ_[p]) ^ (m + m') • w) := by
  have hN0 : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [zpow_natCast] at hv
  have hv' : adq p 𝔤 v = (N : ℚ_[p]) • Y :=
    smul_right_injective _ (pow_ne_zero b Calculus.p_ne) hv
  have h1 : adq p 𝔤 (((p : ℚ_[p]) ^ m * (N : ℚ_[p])⁻¹) • v - (p : ℚ_[p]) ^ (m + m') • w) =
      ((p : ℚ_[p]) ^ m * (N : ℚ_[p])⁻¹) • (N : ℚ_[p]) • (Y - adq p 𝔤 ((p : ℚ_[p]) ^ m' • w)) := by
    rw [map_sub, map_smul, hv', smul_sub, smul_sub]
    simp only [map_smul, smul_smul, mul_assoc, inv_mul_cancel_left₀ hN0, pow_add]
  have h2 := (hk _ _ ((ds_smul_dp hr (ds_smul_dp (Ds.nat N) hY)).mono (j := (E + k : ℕ))
    (by omega)))
  rw [← h1, unq_adq] at h2
  exact h2.mono (by omega)

theorem Rz.perturb {G : Type} [Group G] {f : G →* PMat p d} {V : Submodule ℚ_[p] (PMat p d)}
    {H : Subgroup G} {a E : ℕ} {x y : PMat p d} (h : Rz f V H a E x) (hy : y ∈ V) (hd : Dp E y) :
    Rz f V H a E (x - y) := by
  obtain ⟨u1, u2, g, g1, g2, g3⟩ := h
  refine ⟨sub_mem u1 hy, u2.sub (hd.mono (by omega)), g, g1, g2, ?_⟩
  rw [sc_sub, ← sub_add]
  exact g3.add (dp_sc_of hd (by omega))

theorem rz_of_lg {G : Type} [Group G] {f : G →* PMat p d} {V : Submodule ℚ_[p] (PMat p d)}
    (R : Rep f V) {a E : ℕ} (ha : 2 ≤ a) {g : G} (hg : Dg f a g) :
    Rz f V ⊤ a E (sc (-(a : ℕ)) (lg f g)) :=
  ⟨sc_mem _ (R.log g (hg.mono ha)), dp_unsc (hg.dl ha) (by omega), g, trivial, hg, by
    rw [sc_sc_neg, sub_self]; exact Dp.zero _⟩

/-- Lifts of the basis of the quotient in the realized lattice. -/
theorem exists_lifts (hO : OpenC) (Q : QuotLink M π) : ∃ l, ∀ b E (hE : E + 4 ≤ b), 16 ≤ b →
    ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ →
      Lifts π (rz (oRep p (gen Ω)) (sp p (lieQ (gen Ω))) ⊤ b E hE) l := by
  obtain ⟨c, hc, hO⟩ := hO q₀ d Ω M
  have S := radSys Q
  obtain ⟨k, hk⟩ := ((bnd_vmQ S.σ).unif.and (bnd_mvQ (un M.𝔤)).unif).get
  refine ⟨d ^ 2 + (16 + c), fun b E hE hb p _ hq i => ?_⟩
  obtain ⟨N, hN, hNi, hdeep⟩ := exists_exp M hq
  obtain ⟨g, hG, hg⟩ := exists_open hc hO hq i (E + k + k + 16) (by omega)
  have hh := hdeep g b
  have hG' : DpG p M 16 (g ^ N) := hG.pow (by omega) N
  have hv : (p : ℚ_[p]) ^ (b : ℤ) • adq p M.𝔤 (mvQ π (sc (-(b : ℕ)) (lg (oRep p (gen Ω))
      ((g ^ N) ^ p ^ b)))) = (p : ℚ_[p]) ^ b • (N : ℚ_[p]) • lgP p M g := by
    rw [← map_smul, ← map_smul, ← sc, sc_sc_neg, ← lg_link Q hq (hh.mono hb)
      (hG'.pow (by omega) _), lgP_pow hG'.two, lgP_pow hG.two, Nat.cast_pow]
  have he := lift_aux (E := E + k) hN (hk p).2 (ds_pw hNi) (hg.mono (by omega)) hv
  have hu := (cl_rz hE).smul _ (ds_pw hNi) _ (rz_of_lg (rep M hq) (by omega) hh)
  refine ⟨_, Rz.perturb hu (vmQ_mem S.σ_mem _) (((hk p).1 _ _ he).mono (by omega)), ?_⟩
  rw [map_sub, S.mvQ_vmQ, map_smul, sub_sub_cancel]

end

end ModelSetup.PO
