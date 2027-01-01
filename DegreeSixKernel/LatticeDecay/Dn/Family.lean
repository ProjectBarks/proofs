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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Dn.Fib
public import DegreeSixKernel.LatticeDecay.Dn.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Families of fields whose degree-one counts are pairwise uncorrelated: a second moment
argument, and the compositum of two linearly disjoint fields. -/

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

noncomputable section

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Filter Polynomial Module
open scoped Topology
open Classical

section Moment

variable {K : Type} [Field K] [NumberField K]

theorem ind_nonneg (A : Set (Plc K)) (v : Plc K) : 0 ≤ ind A v := by
  unfold ind; split_ifs <;> simp

theorem Bdd.mul {f g : Plc K → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd fun v => f v * g v :=
  let ⟨C, hC⟩ := hf; let ⟨D, hD⟩ := hg
  ⟨C * D, fun v => (abs_mul _ _).trans_le (mul_le_mul (hC v) (hD v) (abs_nonneg _)
    ((abs_nonneg _).trans (hC v)))⟩

/-- A function of mean one is nonzero outside every finite set. -/
theorem Mean.exists_ne_zero {f : Plc K → ℝ} (hf : Mean 1 f) (T : Finset (Plc K)) :
    ∃ v, v ∉ T ∧ f v ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨-, C, hC⟩ := hf.of_eq_off (Bdd.const 0) T h
  obtain ⟨s, h1, h2⟩ := (hC.and (tendsto_lam.eventually_gt_atTop C)).exists
  simp [ws] at h1
  linarith [le_abs_self (lam s)]

theorem moment_aux {r n c C Λ X Y Z : ℝ} (hr : 1 ≤ r) (hl : 0 ≤ Λ) (hrc : 2 * n ≤ r * c)
    (hW : c * Λ ≤ Z) (hY : Y - (n * r - r) * Λ ≤ C) (hle : r ^ 2 * Z ≤ 2 * r * X + Y)
    (hX : X < r * (c / 4 * Λ - |C|)) : False := by
  have e2 : r ^ 2 * (c * Λ) ≤ r ^ 2 * Z := by gcongr
  have e3 : 2 * n * (r * Λ) ≤ r * c * (r * Λ) := by gcongr
  have e4 : C ≤ 2 * r ^ 2 * |C| := (le_abs_self C).trans
    (le_mul_of_one_le_left (abs_nonneg C) (by nlinarith))
  have e5 : 0 ≤ r * Λ := by positivity
  have e6 := mul_lt_mul_of_pos_left hX (show (0 : ℝ) < 2 * r by positivity)
  ring_nf at hY hle e2 e3 e4 e5 e6
  linarith

/-- **Second moment.** Among `r` pairwise uncorrelated functions of mean one with values in
`[0, n]`, one has mass at least `c/4` on a set `W` of upper density `c`, if `2 n ≤ r c`. -/
theorem exists_frequently_le_ws {r : ℕ} (hr : 0 < r) {n c : ℝ} 
    (hrc : 2 * n ≤ r * c) (f : Fin r → Plc K → ℝ) (hf : ∀ i v, 0 ≤ f i v ∧ f i v ≤ n)
    (h1 : ∀ i, Mean 1 (f i)) (h2 : ∀ i j, i ≠ j → Mean 1 fun v => f i v * f j v)
    {W : Set (Plc K)} (hW : ∃ᶠ s in 𝓝[>] (1 : ℝ), c * lam s ≤ zs W s) :
    ∃ i, ∃ M : ℝ, ∃ᶠ s in 𝓝[>] (1 : ℝ), c / 4 * lam s - M ≤ ws (fun v => f i v * ind W v) s := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set S : Plc K → ℝ := fun v => ∑ i, f i v
  set P : Plc K → ℝ := fun v => ∑ i, ∑ j, if i = j then 0 else f i v * f j v
  have hS : Mean r S := (Mean.sum Finset.univ fun i _ => h1 i).congr (by simp) fun _ => rfl
  have hP : Mean (r * (r - 1)) P := by
    refine (Mean.sum (a := fun _ : Fin r => (r : ℝ) - 1) Finset.univ fun i _ => ?_).congr
      (by simp; ring) fun _ => rfl
    refine (Mean.sum (a := fun j => if i = j then 0 else 1) Finset.univ fun j _ => ?_).congr
      ?_ fun _ => rfl
    · split_ifs with h
      · exact mean_const 0
      · exact h2 i j h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm]
      simp [Nat.cast_sub hr]
  set Q : Plc K → ℝ := fun v => (n - 2 * r) * S v + P v + (r : ℝ) ^ 2
  have hQ : Mean (n * r - r) Q := (((hS.smul (n - 2 * r)).add hP).add (mean_const _)).congr
    (by ring) fun _ => rfl
  have hQge : ∀ v, (S v - r) ^ 2 ≤ Q v := fun v => by
    have : S v * S v ≤ n * S v + P v := by
      simp only [S, P]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => if i = j then 0 else f i v * f j v)
          (Finset.mem_univ i), ite_eq_left rfl, zero_add,
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm]
      gcongr
      exacts [(hf i v).1, (hf i v).2]
    simp only [Q]; nlinarith
  obtain ⟨hQb, C, hC⟩ := hQ
  set U : Fin r → Plc K → ℝ := fun i v => f i v * ind W v
  have hU : ∀ i ∈ Finset.univ, Bdd (U i) := fun i _ => (h1 i).1.mul (bdd_ind W)
  have key : ∀ s : ℝ, 1 < s → c * lam s ≤ zs W s → |ws Q s - (n * r - r) * lam s| ≤ C → 0 ≤ lam s →
      ∃ i, c / 4 * lam s - |C| ≤ ws (U i) s := by
    intro s hs hWs hCs hl
    have hA := (bdd_ind W).smul ((r : ℝ) ^ 2)
    have hB := (Bdd.sum _ hU).smul (2 * (r : ℝ))
    have hle := ws_le_ws hA (hB.add hQb) (fun v => by
      have e : ∑ i, U i v = S v * ind W v := by simp only [U, S, Finset.sum_mul]
      rw [e]
      have := hQge v
      unfold ind; split_ifs <;> nlinarith [sq_nonneg (S v)]) hs
    rw [ws_add hB hQb hs, ws_smul, ws_smul, ws_ind, ws_sum _ hU hs] at hle
    by_contra hno
    push Not at hno
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hno i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact moment_aux (by exact_mod_cast hr) hl hrc hWs (abs_le.1 hCs).2 hle hsum
  exact (frequently_exists.1 ((hW.and_eventually (hC.and ((tendsto_lam.eventually_ge_atTop 0).and
    self_mem_nhdsWithin))).mono fun s ⟨a, b, d, e⟩ => key s e a b d)).imp fun i hi => ⟨_, hi⟩

end Moment

/-! ### Fields generated by a root -/

section Gen

variable {K : Type} [Field K] [NumberField K]

/-- A monic polynomial over `O_K`, irreducible over `K`. -/
def Irr (f : (𝓞 K)[X]) : Prop := f.Monic ∧ Irreducible (f.map (algebraMap (𝓞 K) K))

/-- `t` is a root of `f` generating `L` over `K`. -/
def IsGen (f : (𝓞 K)[X]) {L : Type} [Field L] [Algebra K L] (t : 𝓞 L) : Prop :=
  aeval t f = 0 ∧ Algebra.adjoin K {(t : L)} = ⊤

/-- The number of roots of `f` modulo `φ`. -/
def nroots {p : ℕ} (f : (𝓞 K)[X]) (φ : Res K p) : ℕ := Nat.card {r : ZMod p // f.eval₂ φ r = 0}

theorem Irr.natDegree_ne_zero {f : (𝓞 K)[X]} (hf : Irr f) : f.natDegree ≠ 0 := by
  rw [← hf.1.natDegree_map (algebraMap (𝓞 K) K)]; exact hf.2.natDegree_pos.ne'

theorem Irr.dsc_ne {f : (𝓞 K)[X]} (hf : Irr f) : dsc f ≠ 0 := dsc_ne_zero hf.1 hf.2.separable

theorem Irr.exists_gen {f : (𝓞 K)[X]} (hf : Irr f) : ∃ (E : Ext K) (t : 𝓞 E.M), IsGen f t :=
  exists_ext hf.1 hf.natDegree_ne_zero

theorem irr_of_res {f : (𝓞 K)[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] (φ : Res K p)
    (h : Irreducible (f.map φ)) : Irr f :=
  ⟨hf, (hf.irreducible_iff_irreducible_map_fraction_map (K := K)).1
    (hf.irreducible_of_irreducible_map φ f h)⟩

variable {L : Type} [Field L] [NumberField L] [Algebra K L] {f : (𝓞 K)[X]} {t : 𝓞 L}

theorem IsGen.minpoly_eq (hf : Irr f) (ht : IsGen f t) :
    minpoly K (t : L) = f.map (algebraMap (𝓞 K) K) :=
  (minpoly.eq_of_irreducible_of_monic hf.2 ((aeval_eq_zero_iff t f).mp ht.1) (hf.1.map _)).symm

theorem IsGen.minpoly_int (hf : Irr f) (ht : IsGen f t) : minpoly (𝓞 K) t = f := by
  apply Polynomial.map_injective _ (IsFractionRing.injective (𝓞 K) K)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions K L
    (IsIntegralClosure.isIntegral (𝓞 K) L t), ht.minpoly_eq hf]

theorem IsGen.finrank_eq (hf : Irr f) (ht : IsGen f t) : finrank K L = f.natDegree := by
  rw [← natDegree_minpoly_eq t ht.2, ht.minpoly_int hf]

theorem IsGen.cond (ht : IsGen f t) {m : ℕ} (hm : Bez f m) : (m : 𝓞 L) ∈ conductor (𝓞 K) t :=
  (mem_conductor_different t ht.2 ht.1 (hm.dvd ht.1)).1

/-- Outside the conductor, extensions of `φ` correspond to roots of `f` modulo `φ`. -/
theorem IsGen.fib_eq (hf : Irr f) (ht : IsGen f t) {m : ℕ} (hm : Bez f m) {p : ℕ}
    [Fact p.Prime] (hp : ¬ p ∣ m) (φ : Res K p) : fib L φ = nroots f φ := by
  have hc := ht.cond hm
  have hmin := ht.minpoly_int hf
  refine Nat.card_congr (Equiv.ofBijective (fun ψ => ⟨ψ.1 t, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨ψ, rfl⟩ := ψ
    rw [← map_aeval, ht.1, map_zero]
  · intro ψ χ h
    have h' : ψ.1 t = χ.1 t := congrArg Subtype.val h
    refine Subtype.ext (RingHom.ext fun x => ?_)
    obtain ⟨q, hq⟩ := exists_poly_of_conductor hc x
    apply mul_left_cancel₀ (natCast_ne_zero_of_not_dvd hp)
    have e : ∀ ρ : {ψ : Res L p // res K ψ = φ}, (m : ZMod p) * ρ.1 x = q.eval₂ φ (ρ.1 t) :=
      fun ρ => by rw [← map_natCast ρ.1, ← map_mul, ← hq, map_aeval, ρ.2]
    rw [e, e, h']
  · rintro ⟨r, hr⟩
    obtain ⟨ψ, h1, h2⟩ := exists_ext_res hc hp φ (hmin ▸ hr)
    exact ⟨⟨ψ, h1⟩, Subtype.ext h2⟩

theorem not_dvd_of_notMem {p m : ℕ} [Fact p.Prime] (φ : Res K p)
    (h : (m : 𝓞 K) ∉ (Res.place φ).asIdeal) : ¬ p ∣ m := fun hd => h (by
  rw [Res.mem_place, map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)

theorem map_map_int (f : (𝓞 K)[X]) :
    (f.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) L) =
      (f.map (algebraMap (𝓞 K) K)).map (algebraMap K L) := by
  rw [Polynomial.map_map, Polynomial.map_map]; rfl

/-- `f` stays irreducible over `L` if it is irreducible modulo a place of `L` of prime
norm. -/
theorem irr_map_of_res (hf : f.Monic) {p : ℕ} [Fact p.Prime] (ψ : Res L p)
    (h : Irreducible (f.map (res K ψ))) : Irr (f.map (algebraMap (𝓞 K) (𝓞 L))) :=
  irr_of_res (hf.map _) ψ (by rwa [Polynomial.map_map])

/-- The product of the degree-one counts of two linearly disjoint fields has mean one. -/
theorem mean_r1_mul {E : Type} [Field E] [NumberField E] [Algebra K E] (hf : Irr f)
    (ht : IsGen f t) (hE : Irr (f.map (algebraMap (𝓞 K) (𝓞 E)))) :
    Mean 1 fun v : Plc K => r1 E v * r1 L v := by
  obtain ⟨F, u, hu⟩ := hE.exists_gen
  let _ : Algebra K F.M := ((algebraMap E F.M).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E F.M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set m := dsc f
  have hm := bez_dsc hf.natDegree_ne_zero
  have hm' := hm.map (algebraMap (𝓞 K) (𝓞 E))
  refine (mean_r1 K F.M).of_eq_off (bdd_r1.mul bdd_r1) (finite_mem (k := K) hf.dsc_ne).toFinset
    fun v hv => ?_
  by_cases hpr : ∃ p, p.Prime ∧ Ideal.absNorm v.asIdeal = p
  · obtain ⟨p, hpr, e⟩ := hpr
    have := Fact.mk hpr
    obtain ⟨φ, rfl⟩ := exists_res_place v e
    have hp := not_dvd_of_notMem φ (fun h => hv ((Set.Finite.mem_toFinset _).2 h))
    rw [r1_eq_fib, r1_eq_fib, r1_eq_fib, ← Nat.cast_mul, Nat.cast_inj, fib_comp (M := E),
      ht.fib_eq hf hm hp]
    have : ∀ ψ : {ψ : Res E p // res K ψ = φ}, fib F.M ψ.1 = nroots f φ := by
      rintro ⟨ψ, rfl⟩
      refine (hu.fib_eq hE hm' hp ψ).trans ?_
      rw [nroots, nroots]; simp only [eval₂_map]; rfl
    rw [finsum_congr this, mul_comm]
    exact le_antisymm (finsum_le_const _ _ fun _ => le_rfl) (const_le_finsum _ _ fun _ => le_rfl)
  · simp [r1_eq_zero fun h : (Ideal.absNorm v.asIdeal).Prime => hpr ⟨_, h, rfl⟩]

end Gen

end LatticeDecay.Dn

end
end
