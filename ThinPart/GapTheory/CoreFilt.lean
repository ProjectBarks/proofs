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

public import ThinPart.GapTheory.FiltCov

@[expose] public section

set_option linter.all false

/-!
# The matrix constructor of the filtration of a cover

`filtC N R d` proves `FiltC N R d`. The subgroup `K v j` consists of the elements acting
trivially on `lieLat r / v` all of whose conjugates are congruent to `1` modulo
`w ^ (j + 1 + loss w N)` at every prime `w` of `L` above `v`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Flt

open Matrix Finset Real NumberField ThinPart
open Shared.Tor Shared.Torus
open Shared.Exp (und rc_und exists_over)
open GapTheory.Lift (loss loss_eq_zero)
open GapTheory.Lat (lieLat)
open LevelTheory (logq logN logq_nonneg)
open LevelTheory.Sh (cgL dl mem_cg cg_anti Good Filt inΓ_of_imgK)
open scoped Classical

noncomputable section

/-! ### Auxiliary bounds -/

/-- A common threshold for finitely many upward closed conditions. -/
theorem exists_ge {ι : Type*} (s : Finset ι) {Q : ι → ℕ → Prop}
    (hm : ∀ l c c', c ≤ c' → Q l c → Q l c') (h : ∀ l ∈ s, ∃ c, Q l c) :
    ∃ c, ∀ l ∈ s, Q l c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert l s _ ih =>
    obtain ⟨c, hc⟩ := ih fun l hl => h l (mem_insert_of_mem hl)
    obtain ⟨c', hc'⟩ := h l (mem_insert_self _ _)
    exact ⟨max c c', fun l' hl' => (mem_insert.1 hl').elim
      (fun e => e ▸ hm _ _ _ (le_max_right _ _) hc')
      fun hl' => hm _ _ _ (le_max_left _ _) (hc l' hl')⟩

section Cost
variable {k : Type} [Field k] [NumberField k]

theorem logq_le_of_mem {a : 𝓞 k} (ha : a ≠ 0) {v : Pm k} (h : a ∈ v.asIdeal) :
    logq v ≤ (ord v (a : k) : ℝ) * logq v :=
  le_mul_of_one_le_left (logq_nonneg v) (by exact_mod_cast ord_coe_pos ha h)

theorem ord_mul_logq_nonneg (a : 𝓞 k) (v : Pm k) : 0 ≤ (ord v (a : k) : ℝ) * logq v := by
  refine mul_nonneg ?_ (logq_nonneg v)
  rcases eq_or_ne a 0 with rfl | ha
  · simp [ord]
  · exact_mod_cast (dp_iff (by simpa using ha)).1 (dp_coe v a)

/-- The cost of the bad primes. -/
theorem sum_bad (p₀ : ℕ) {a : 𝓞 k} (ha : a ≠ 0) (s : Finset (Pm k)) :
    ∑ v ∈ s.filter (¬ Good a p₀ ·), logq v ≤
      Module.finrank ℚ k * log p₀.factorial + logN a + log |(discr k : ℝ)| := by
  have h1 := LevelTheory.Place.sum_small_le (p₀ := p₀) (s.filter (rc · ≤ p₀))
    fun v hv => (mem_filter.1 hv).2
  have h2 : ∑ v ∈ s, (ord v (a : k) : ℝ) * logq v ≤ logN a := LevelTheory.Place.sum_ord_le ha s
  have h3 := LevelTheory.Place.sum_ram_le s
  rw [Nat.cast_natAbs, Int.cast_abs] at h3
  refine le_trans ?_ (add_le_add (add_le_add h1 h2) h3)
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have g1 := ord_mul_logq_nonneg a v
  have g2 : 0 ≤ (((LevelTheory.Place.ofPrime v).e - 1 : ℕ) : ℝ) * log (Ideal.absNorm v.asIdeal) :=
    mul_nonneg (Nat.cast_nonneg _) (logq_nonneg v)
  have g3 := logq_nonneg v
  by_cases hp : rc v ≤ p₀
  · rw [if_pos hp]; change _ ≤ logq v + _ + _; split_ifs <;> linarith
  rw [if_neg hp, zero_add]
  by_cases hg : Good a p₀ v
  · rw [if_neg (not_not.2 hg)]; linarith
  rw [if_pos hg]
  by_cases hv : a ∈ v.asIdeal
  · linarith [logq_le_of_mem ha hv]
  have hr : (rc v : 𝓞 k) ∈ v.asIdeal ^ 2 := by_contra fun hr => hg ⟨hv, not_le.1 hp, hr⟩
  have h4 : ((2 : ℕ) : ℤ) ≤ LevelTheory.Place.ord (v.valuation k) ((rc v : 𝓞 k) : k) :=
    (dp_iff (by simpa using rc_ne v)).1 (dp_coe_pow.2 hr)
  rw [LevelTheory.Place.ord_coe v (Nat.cast_ne_zero.2 (rc_prime v).ne_zero)] at h4
  have h5 : 1 ≤ (LevelTheory.Place.ofPrime v).e - 1 := by
    rw [LevelTheory.Place.ofPrime_e]
    change 1 ≤ multiplicity v.asIdeal (Ideal.span {(rc v : 𝓞 k)}) - 1
    omega
  have : logq v ≤ (((LevelTheory.Place.ofPrime v).e - 1 : ℕ) : ℝ) *
      log (Ideal.absNorm v.asIdeal) :=
    le_mul_of_one_le_left g3 (by exact_mod_cast h5)
  linarith

end Cost

variable {A : Shared.Amb} {P : Shared.Arith A} {r : Shared.Rat P} {L : Type} [Field L]
  [NumberField L] [Algebra P.k L] {n R : ℕ}

namespace Cov
variable (C : Cov r L n R) (N : ℕ)

/-! ### The subgroups -/

/-- The congruence subgroups above `v`. -/
def Kv (v : Pm P.k) (j : ℕ) : Subgroup C.X := ⨅ w : abv L v, kw C.u w (j + 1 + loss w.1 N)

/-- The filtration. -/
def K (v : Pm P.k) (j : ℕ) : Subgroup C.X := C.Kv N v j ⊓ cgL r C.rep C.mem v 1

/-- The depth at `w` ensuring membership in `K v j`. -/
def tg (w : Pm L) (j : ℕ) : ℕ := j + 1 + loss w N + 2 * C.β w

variable {C N} {v : Pm P.k} {w : Pm L} {j : ℕ} {x : C.X}

theorem mem_Kv : x ∈ C.Kv N v j ↔ ∀ w ∈ abv L v, x ∈ kw C.u w (j + 1 + loss w N) := by
  simp [Kv, Subgroup.mem_iInf]

theorem cg_of_K (h : x ∈ C.K N v j) (hw : und P.k w = v) :
    Cg w (j + 1 + loss w N : ℕ) (C.u x) := cg_of_kw (mem_Kv.1 h.1 w (mem_abv.2 hw))

theorem mem_K (h1 : x ∈ cgL r C.rep C.mem v 1)
    (h : ∀ w ∈ abv L v, Cg w (C.tg N w j) (C.u x)) : x ∈ C.K N v j :=
  ⟨mem_Kv.2 fun w hw => mem_kw (dm_u w) (by omega) (by
    have := h w hw; rw [tg] at this; push_cast at this ⊢; exact this), h1⟩

theorem index_Kv (v : Pm P.k) (j : ℕ) : (C.Kv N v j).index ≠ 0 ∧ (C.Kv N v j).index ≤
    ∏ w ∈ abv L v, Ideal.absNorm w.asIdeal ^ (n * n * (j + 1 + loss w N + 4 * C.β w)) := by
  have h := fun w : abv L v => index_kw_le (dm_u (C := C) w.1) (j := j + 1 + loss w.1 N) (by omega)
  refine ⟨Subgroup.index_iInf_ne_zero fun w => (h w).1, (Subgroup.index_iInf_le _).trans ?_⟩
  rw [← prod_coe_sort (abv L v)]
  exact prod_le_prod' fun w _ => (h w).2

theorem idx_eq (v : Pm P.k) (j : ℕ) :
    (C.K N v j).relIndex (cgL r C.rep C.mem v 1) = (C.Kv N v j).relIndex (cgL r C.rep C.mem v 1) :=
  Subgroup.inf_relIndex_right _ _

theorem index_K (v : Pm P.k) (j : ℕ) : (C.K N v j).index ≠ 0 :=
  Subgroup.index_inf_ne_zero (index_Kv v j).1 (LevelTheory.index_cg_ne_zero 1)

instance (v : Pm P.k) (j : ℕ) : (C.Kv N v j).Normal := Subgroup.normal_iInf_normal inferInstance

instance (v : Pm P.k) (j : ℕ) : (C.K N v j).Normal := Subgroup.normal_inf_normal _ _

/-- The cost of the shallow subgroup at `w`. -/
def cost (C : Cov r L n R) (N : ℕ) (w : Pm L) : ℝ :=
  n * n * ((1 + loss w N + 4 * C.β w : ℕ) : ℝ) * logq w

theorem log_idx_le (v : Pm P.k) :
    log ((C.K N v 0).relIndex (cgL r C.rep C.mem v 1)) ≤ ∑ w ∈ abv L v, C.cost N w := by
  obtain ⟨h0, h1⟩ := index_Kv (C := C) (N := N) v 0
  rw [idx_eq]
  have hd : (C.Kv N v 0).relIndex (cgL r C.rep C.mem v 1) ∣ (C.Kv N v 0).index :=
    Subgroup.relIndex_dvd_index_of_normal _ _
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
  have h3 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero h0 hd)
  refine (log_le_log (Nat.cast_pos.2 h3) (Nat.cast_le.2 (h2.trans h1))).trans_eq ?_
  rw [Nat.cast_prod, log_prod fun w _ => by
    have := LevelTheory.Place.two_le_absNorm w; positivity]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_pow, log_pow, cost, logq]; push_cast; ring

/-! ### Good primes -/

theorem loss_zero (hv : N < rc v) (hw : und P.k w = v) : loss w N = 0 :=
  loss_eq_zero fun h => by
    have := (Nat.Prime.dvd_factorial (rc_prime w)).1 ((nat_mem_iff _).1 h)
    rw [← rc_und (k := P.k), hw] at this; omega

theorem mem_K_good (hb : C.b ∉ v.asIdeal) (hv : N < rc v) :
    x ∈ C.K N v 0 ↔ ∀ w : Pm L, und P.k w = v → Cg w 1 (C.u x) := by
  constructor
  · intro h w hw; exact (cg_of_K h hw).mono (by push_cast; omega)
  · intro h
    obtain ⟨w, rfl⟩ := exists_over (L := L) v
    refine mem_K (mem_C_of_cg hb (h w rfl)) fun w' hw' => ?_
    have e := mem_abv.1 hw'
    rw [tg, loss_zero hv e, β_eq_zero (w := w') (by rw [Off, e]; exact hb)]; exact h w' e

theorem idx_good {R₀ d : ℕ} (hN : n ≤ N) (hR : R ≤ R₀) (hd : Module.finrank P.k L ≤ d)
    (hb : C.b ∉ v.asIdeal) (hv : N < rc v) :
    (C.K N v 0).relIndex (cgL r C.rep C.mem v 1) ≤ (max N 1 ^ R₀) ^ d := by
  have h : ∀ w : abv L v, (kw C.u w (0 + 1 + loss w.1 N)).relIndex (cgL r C.rep C.mem v 1) ≤
      max N 1 ^ R₀ := fun ⟨w, hw⟩ => by
    obtain rfl := mem_abv.1 hw
    refine (GapTheory.Lift.relIndex_le_of_triv1 C.u _ _ (fun x _ => C.bd x) (fun x _ => C.det1 x)
      (fun x hx => triv1 hb hx) fun x hx h1 => ?_).2.trans
      (GapTheory.Lift.prod_sz_le (by simpa using hR) fun l => (GapTheory.Lift.sz_le l).trans hN)
    have := mem_kw (dm_u w) (j := 0 + 1 + loss w N) (by omega) (x := x)
    refine this ?_
    rw [loss_zero hv rfl, β_eq_zero hb]; exact h1
  rw [idx_eq, Kv]
  refine (Subgroup.relIndex_iInf_le _).trans ((prod_le_pow_card _ _ _ fun w _ => h w).trans ?_)
  rw [card_univ, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by positivity) ((card_abv_le v).trans hd)

/-! ### Depth -/

theorem exists_deep' (hN : n ≤ N) (v : Pm P.k) (j : ℕ) : ∃ m, ∀ x ∈ C.K N v 0,
    x ∈ cgL r C.rep C.mem v m → x ∈ C.K N v j := by
  obtain ⟨m, hm⟩ := exists_ge (abv L v) (Q := fun w m => ∀ x, Cg w (loss w N + 1 : ℕ) (C.u x) →
    x ∈ cgL r C.rep C.mem (und P.k w) m → Cg w (C.tg N w j) (C.u x))
    (fun w m m' h h' x h1 h2 => h' x h1 (cg_anti _ h h2)) fun w _ => exists_deep hN w _
  exact ⟨m, fun x hx hx' => mem_K hx.2 fun w hw => by
    obtain rfl := mem_abv.1 hw
    exact hm w hw x ((cg_of_K hx rfl).mono (by push_cast; omega)) hx'⟩

theorem exists_pow' {f : ℕ} (hf : ∀ l, 0 < GapTheory.Lift.sz C.blk l → GapTheory.Lift.sz C.blk l ∣ f) (v : Pm P.k) (j : ℕ) :
    ∃ m, ∀ x, x ∈ cgL r C.rep C.mem v m → x ^ f ∈ C.K N v j ∧ x ^ f ∈ C.K N v 0 := by
  obtain ⟨m, hm⟩ := exists_ge (abv L v) (Q := fun w m => ∀ x,
    x ∈ cgL r C.rep C.mem (und P.k w) m → Cg w (C.tg N w j) (C.u (x ^ f)))
    (fun w m m' h h' x h2 => h' x (cg_anti _ h h2)) fun w _ => exists_pow hf w _
  refine ⟨max m 1, fun x hx => ?_⟩
  have h1 : x ^ f ∈ cgL r C.rep C.mem v 1 := pow_mem (cg_anti v (le_max_right _ _) hx) f
  have h2 : ∀ w ∈ abv L v, Cg w (C.tg N w j) (C.u (x ^ f)) := fun w hw =>
    hm w hw x (by rw [mem_abv.1 hw]; exact cg_anti v (le_max_left _ _) hx)
  exact ⟨mem_K h1 h2, mem_K h1 fun w hw => (h2 w hw).mono (by unfold tg; push_cast; omega)⟩

/-! ### The transfer -/

/-- The rational matrix of `φ x`. -/
def h (C : Cov r L n R) (x : C.X) : Mat P.m P.k := (C.rat x).choose

theorem h_eq (x : C.X) : ((C.φ x : GL (Fin P.m) (AlgebraicClosure P.k)) :
    Mat P.m (AlgebraicClosure P.k)) = (C.h x).map (algebraMap P.k _) := (C.rat x).choose_spec

theorem h_one : C.h 1 = 1 := by
  have := h_eq (C := C) (x := 1)
  rw [map_one, Units.val_one, ← Matrix.map_one (algebraMap P.k (AlgebraicClosure P.k))
    (map_zero _) (map_one _)] at this
  exact (Matrix.map_injective (algebraMap P.k _).injective this).symm

theorem exists_nat_b : ∃ c : ℕ, 0 < c ∧ ∀ w x, Dm w (-on w c) (C.u x : Mat n L) := by
  have h0 : 0 < (Algebra.norm ℤ C.b).natAbs := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 C.b_ne)
  refine ⟨_, h0, fun w x => (dm_u w x).mono ?_⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {C.b}))
  rw [Ideal.absNorm_span_singleton] at ht
  have ht0 : algebraMap P.k L t ≠ 0 := fun e => by
    have : ((Algebra.norm ℤ C.b).natAbs : L) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    apply this
    rw [← map_natCast (algebraMap P.k L), ← map_natCast (algebraMap (𝓞 P.k) P.k), ht, map_mul,
      map_mul]
    exact mul_eq_zero_of_right _ e
  have e : on w (Algebra.norm ℤ C.b).natAbs = C.β w + ord w (algebraMap P.k L t) := by
    rw [on, ← map_natCast (algebraMap P.k L), ← map_natCast (algebraMap (𝓞 P.k) P.k), ht,
      map_mul, map_mul, ← ord_bL]
    exact ord_mul bL_ne ht0
  have : 0 ≤ ord w (algebraMap P.k L t) :=
    (dp_iff ht0).1 (dp_coe w (algebraMap (𝓞 P.k) (𝓞 L) t))
  omega

theorem exists_lip : ∃ c : ℕ, 0 < c ∧ (∀ w x, Dm w (-on w c) (C.u x : Mat n L)) ∧
    ∀ w x (i : ℕ), Cg w i (C.u x) → Dk w (i - on w c) (C.h x - 1) := by
  obtain ⟨c, hc, hu⟩ := exists_nat_b (C := C)
  obtain ⟨q, hq⟩ := C.poly
  have hl : ∀ p : Fin P.m × Fin P.m, Lip C.u fun x => algebraMap P.k L (C.h x p.1 p.2) :=
    fun p => lip_of_poly C.emb.toRingHom hc hu (q p.1 p.2) fun x => by
      have := congrFun (congrFun ((h_eq x).symm.trans (hq x)) p.1) p.2
      exact (C.emb.commutes _).trans this
  choose d hd hl using hl
  have hD : 0 < ∏ p, d p := prod_pos fun p _ => hd p
  refine ⟨c * ∏ p, d p, by positivity, fun w x => (hu w x).mono ?_, fun w x i hi =>
    dk_sub' fun a b => ?_⟩
  · have := on_nonneg w hD; rw [on_mul w hc hD]; omega
  obtain ⟨t, ht⟩ := dvd_prod_of_mem d (mem_univ (a, b))
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [ht, e, mul_zero] at hD; omega
  have h1 := (hl (a, b)).mono (hd _) ht0
  rw [← ht] at h1
  have h2 := ((h1.mono hD hc) w x).2 i hi
  rw [mul_comm] at h2
  simpa [h_one, Matrix.one_apply, apply_ite (algebraMap P.k L)] using h2

theorem exists_S : ∃ (S : Finset (Pm P.k)) (m : Pm P.k → ℕ), ∀ x,
    (∀ v ∈ S, x ∈ C.K N v (m v)) → LevelTheory.Sh.InΓ r (C.rep x) := by
  obtain ⟨c, hc, hu, hl⟩ := exists_lip (C := C)
  have hN := P.N_pos
  have hcN : 0 < c * P.N := by positivity
  obtain ⟨m, hm⟩ : ∃ m : Pm P.k → ℕ, ∀ w : Pm L, on w c + on w P.N ≤ m (und P.k w) :=
    ⟨fun v => (abv L v).sup fun w => (on w c + on w P.N).toNat, fun w => by
      have := le_sup (s := abv L (und P.k w)) (f := fun w => (on w c + on w P.N).toNat)
        (mem_abv.2 rfl)
      dsimp only; omega⟩
  refine ⟨pms P.k hcN, m, fun x hx => ?_⟩
  refine inΓ_of_imgK (C.mem x) ⟨C.φ x, ⟨C.cov x, C.h x, h_eq x, (P.N : P.k)⁻¹ • (C.h x - 1), ?_, ?_⟩, C.acts x⟩
  · refine int_of_dk (L := L) (X := (P.N : P.k)⁻¹ • (C.h x - 1)) fun w => ?_
    rw [Dk, Matrix.map_smul' _ _ _ (map_mul _), map_inv₀, map_natCast,
      dm_smul_iff (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne')),
      ord_inv (Nat.cast_ne_zero.2 hN.ne'), zero_sub, neg_neg]
    by_cases hw : rc w ∣ c * P.N
    · have h1 := cg_of_K (hx (und P.k w) ((mem_pms hcN).2 (by rwa [rc_und]))) rfl
      have h2 := hm w
      exact (hl w x _ h1).mono (by change on w P.N ≤ _; omega)
    · have e1 : on w c = 0 := ord_nat_eq_zero fun d => hw (d.mul_right _)
      have e2 : on w P.N = 0 := ord_nat_eq_zero fun d => hw (d.mul_left _)
      have := hl w x 0 (cg_zero_iff.2 ((hu w x).mono (by omega)))
      change Dm w (on w P.N) _
      exact this.mono (by omega)
  · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]

/-! ### The cost -/

theorem sum_cost_le {d p₀ : ℕ} (hN : n ≤ N) (hd : Module.finrank P.k L ≤ d) {a : 𝓞 P.k}
    (ha : a ≠ 0) (S : Finset (Pm P.k)) :
    ∑ v ∈ S.filter (¬ Good a p₀ ·), log ((C.K N v 0).relIndex (cgL r C.rep C.mem v 1)) ≤
      N * N * d * (4 + log N.factorial) * size a C.b p₀ := by
  set B := S.filter (¬ Good a p₀ ·)
  set T := B.biUnion (abv L)
  have hdis : (B : Set (Pm P.k)).PairwiseDisjoint (abv L) := fun v _ v' _ hne =>
    disjoint_left.2 fun w h h' => hne ((mem_abv.1 h).symm.trans (mem_abv.1 h'))
  have hdeg : (Module.finrank ℚ L : ℝ) = Module.finrank P.k L * P.deg := by
    rw [Shared.Arith.deg, ← Nat.cast_mul, mul_comm, Module.finrank_mul_finrank ℚ P.k L]
  have hdeg0 : 0 ≤ P.deg := Nat.cast_nonneg _
  have hdd : (Module.finrank P.k L : ℝ) ≤ d := by exact_mod_cast hd
  have s1 : ∑ w ∈ T, logq w ≤ d * (P.deg * log p₀.factorial + logN a + log P.dsc) := by
    rw [sum_biUnion hdis]
    refine (sum_le_sum fun v _ => sum_abv_le v).trans ?_
    rw [← mul_sum]
    exact mul_le_mul hdd (sum_bad p₀ ha S) (sum_nonneg fun v _ => logq_nonneg v) (by positivity)
  have s2 : ∑ w ∈ T, (loss w N : ℝ) * logq w ≤ d * (P.deg * log N.factorial) := by
    have := sum_ord_nat_le N.factorial_ne_zero T
    rw [hdeg, mul_assoc] at this
    refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) (this.trans
      (mul_le_mul_of_nonneg_right hdd (mul_nonneg hdeg0 (log_natCast_nonneg _))))
    rw [loss, ← Int.cast_natCast, Int.toNat_of_nonneg (GapTheory.Lift.ordv_nonneg
      N.factorial_ne_zero)]; rfl
  have hb0 : 0 ≤ logN C.b := log_natCast_nonneg _
  have ha0 : 0 ≤ logN a := log_natCast_nonneg _
  have s3 : ∑ w ∈ T, (C.β w : ℝ) * logq w ≤ d * logN C.b := by
    refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) ((sum_ord_alg_le C.b_ne T).trans
      (mul_le_mul_of_nonneg_right hdd hb0))
    rw [ord_bL, Int.cast_natCast]
  have s4 : ∑ w ∈ T, C.cost N w = n * n * (∑ w ∈ T, logq w + ∑ w ∈ T, (loss w N : ℝ) * logq w +
      4 * ∑ w ∈ T, (C.β w : ℝ) * logq w) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun w _ => by rw [cost]; push_cast; ring
  have l1 := log_natCast_nonneg N.factorial
  have l2 : 0 ≤ P.deg * log p₀.factorial := mul_nonneg hdeg0 (log_natCast_nonneg _)
  have l3 : 0 ≤ log P.dsc := log_nonneg P.one_le_dsc
  have e : size a C.b p₀ = logN a + logN C.b + P.deg + P.deg * log p₀.factorial + log P.dsc := by
    rw [size]; ring
  have z0 : 0 ≤ size a C.b p₀ := by rw [e]; positivity
  have s5 : P.deg * log p₀.factorial + logN a + log P.dsc + P.deg * log N.factorial +
      4 * logN C.b ≤ (4 + log N.factorial) * size a C.b p₀ := by
    have : P.deg * log N.factorial ≤ log N.factorial * size a C.b p₀ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by rw [e]; linarith) l1
    have : P.deg * log p₀.factorial + logN a + log P.dsc + 4 * logN C.b ≤
        4 * size a C.b p₀ := by rw [e]; linarith
    linarith
  have s6 : ∑ w ∈ T, logq w + ∑ w ∈ T, (loss w N : ℝ) * logq w +
      4 * ∑ w ∈ T, (C.β w : ℝ) * logq w ≤ d * ((4 + log N.factorial) * size a C.b p₀) := by
    have := mul_le_mul_of_nonneg_left s5 (Nat.cast_nonneg (α := ℝ) d)
    linarith
  have hn : (n : ℝ) * n ≤ N * N := by exact_mod_cast Nat.mul_le_mul hN hN
  refine (sum_le_sum fun v _ => log_idx_le v).trans ?_
  rw [← sum_biUnion hdis]
  change ∑ w ∈ T, C.cost N w ≤ _
  rw [s4]
  calc _ ≤ (n : ℝ) * n * (d * ((4 + log N.factorial) * size a C.b p₀)) :=
        mul_le_mul_of_nonneg_left s6 (by positivity)
    _ ≤ (N : ℝ) * N * (d * ((4 + log N.factorial) * size a C.b p₀)) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- Lifting deep elements. -/
theorem exists_lift {f : ℕ} (hf : ∀ l, 0 < GapTheory.Lift.sz C.blk l → GapTheory.Lift.sz C.blk l ∣ f) (S : Finset (Pm P.k))
    (m : Pm P.k → ℕ) (v : Pm P.k) (t : ℕ) :
    ∃ (T : Finset (Pm P.k)) (j : ℕ), v ∉ T ∧ ∀ g ∈ dl r, r.DeepOff (lieLat r) T j g →
      ∃ x, (∀ w ∈ S, w ≠ v → x ∈ C.K N w 0 ⊓ C.K N w (m w)) ∧ C.rep x = g ^ (C.e0 * f * t) := by
  obtain ⟨j, hj⟩ := exists_ge (S.erase v) (Q := fun w j => ∀ x,
    x ∈ cgL r C.rep C.mem w j → x ^ f ∈ C.K N w (m w) ∧ x ^ f ∈ C.K N w 0)
    (fun w j j' h h' x hx => h' x (cg_anti w h hx)) fun w _ => exists_pow' hf w _
  refine ⟨S.erase v, j, notMem_erase v S, fun g hg' hgd => ?_⟩
  obtain ⟨x, hx⟩ := C.lift0 g hg'
  refine ⟨(x ^ f) ^ t, fun w hw hne => ?_, ?_⟩
  · have h0 : (⟨g, hg'⟩ : dl r) ∈ cgL r (dl r).subtype (fun g => g.2) w j :=
      mem_cg.2 (hgd.2.2.2 w (mem_erase.2 ⟨hne, hw⟩))
    have h1 : x ∈ cgL r C.rep C.mem w j := by
      have := mem_cg.1 (pow_mem h0 C.e0)
      rw [mem_cg, hx]; exact this
    obtain ⟨h2, h3⟩ := hj w (mem_erase.2 ⟨hne, hw⟩) x h1
    exact ⟨pow_mem h3 t, pow_mem h2 t⟩
  · rw [map_pow, map_pow, hx, ← pow_mul, ← pow_mul, mul_assoc]

end Cov

open Cov

/-- **The matrix constructor of the filtration.** -/
theorem filtC (N R₀ d : ℕ) : FiltC N R₀ d := by
  set Q := (max N 1 ^ R₀) ^ d
  have hQ : 0 < Q := by positivity
  refine ⟨N.factorial * Q, N, N * N * d * (4 + log N.factorial),
    Nat.mul_pos N.factorial_pos hQ, by have := log_natCast_nonneg N.factorial; positivity, ?_⟩
  intro A P r L _ _ _ n R C e p₀ a E hN hR hd he hfe hp ha hab hE
  obtain ⟨S, m, hS⟩ := exists_S (C := C) (N := N)
  have hg : ∀ v, Good a p₀ v → C.b ∉ v.asIdeal ∧ N < rc v := fun v hv =>
    ⟨hab v hv.1, hp.trans_lt hv.2.1⟩
  have hf : ∀ l, 0 < GapTheory.Lift.sz C.blk l → GapTheory.Lift.sz C.blk l ∣ N.factorial * Q := fun l hl =>
    (Nat.dvd_factorial hl ((GapTheory.Lift.sz_le l).trans hN)).mul_right _
  refine ⟨⟨⟨C.K N, S, fun _ => 0, m, fun _ _ _ => inferInstance, fun v _ j => index_K v j,
    fun _ _ => inf_le_right, fun v _ => ?_⟩, hS, (sum_cost_le hN hd ha S).trans hE,
    fun v _ hv => ?_, fun v _ _ => ?_, fun v hv x => mem_K_good (hg v hv).1 (hg v hv).2⟩⟩
  · obtain ⟨j, hj⟩ := exists_deep' (C := C) hN v (m v)
    exact ⟨j, fun x hx => hj x hx.1 hx.2⟩
  · exact (idx_good hN hR hd (hg v hv).1 (hg v hv).2).trans
      (Nat.le_of_dvd he ((dvd_mul_left Q _).trans ((dvd_mul_left _ _).trans hfe)))
  · obtain ⟨t, rfl⟩ := hfe
    exact Cov.exists_lift hf S m v t

end

end GapTheory.Flt
