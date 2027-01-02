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

public import HomologyGrowth.CheapRebuilding.Restrict

@[expose] public section

/-!
# Domination of mapping tori of permutations
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C Ω : Type}

/-- Degree of a vertex (`false`) or an edge (`true`). -/
def cycDeg (b : Bool) : ℕ := if b then 2 else 1

/-- The differential of the mapping torus of `σ`. -/
def cycD (σ : Ω → Ω) : Mp (Ω × Bool) (Ω × Bool) :=
  lin fun x => if x.2 then bs (σ x.1, false) - bs (x.1, false) else 0

theorem cycD_t (σ : Ω → Ω) (x : Ω) : cycD σ (bs (x, true)) = bs (σ x, false) - bs (x, false) := by
  simp [cycD]
theorem cycD_f (σ : Ω → Ω) (x : Ω) : cycD σ (bs (x, false)) = 0 := by simp [cycD]

/-- The path of length `n` starting at `x`. -/
def path (σ : Ω → Ω) (x : Ω) (n : ℕ) : Ch (Ω × Bool) := ∑ i ∈ Finset.range n, bs (σ^[i] x, true)

theorem path_zero (σ : Ω → Ω) (x : Ω) : path σ x 0 = 0 := by simp [path]
theorem path_succ (σ : Ω → Ω) (x : Ω) (n : ℕ) :
    path σ x (n + 1) = bs (x, true) + path σ (σ x) n := by
  rw [path, Finset.sum_range_succ', add_comm]; rfl

theorem cycD_path (σ : Ω → Ω) (x : Ω) (n : ℕ) :
    cycD σ (path σ x n) = bs (σ^[n] x, false) - bs (x, false) := by
  induction n generalizing x with
  | zero => simp [path_zero]
  | succ n ih => rw [path_succ, map_add, ih, cycD_t, Function.iterate_succ_apply]; abel

theorem supp_path (σ : Ω → Ω) (x : Ω) (n : ℕ) : Supp (fun y => y.2 = true) (path σ x n) :=
  Supp.sum _ _ fun _ _ => Supp.single (p := fun y : Ω × Bool => y.2 = true) rfl 1

theorem nrm_path (σ : Ω → Ω) (x : Ω) (n : ℕ) : nrm (path σ x n) ≤ n :=
  (nrm_sum_le _ _).trans (by simp)

section
variable (σ : Ω → Ω) (S : Ω → Prop) (hS : ∀ x, ∃ n, S (σ^[n] x))

/-- Distance to the next marked point. -/
def dist (x : Ω) : ℕ := Nat.find (hS x)

def nxt (x : Ω) : {x // S x} := ⟨σ^[dist σ S hS x] x, Nat.find_spec (hS x)⟩

theorem dist_zero {x : Ω} (h : S x) : dist σ S hS x = 0 := (Nat.find_eq_zero _).2 h
theorem nxt_zero (x : {x // S x}) : nxt σ S hS x = x := Subtype.ext (by simp [nxt, dist_zero σ S hS x.2])

theorem dist_succ {x : Ω} (h : ¬ S x) : dist σ S hS x = dist σ S hS (σ x) + 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt (Nat.find_eq_zero (hS x)).1 h)
  change dist σ S hS x = n + 1 at hn
  rw [hn]; congr 1
  symm
  refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm => ?_⟩
  · have := Nat.find_spec (hS x)
    change S (σ^[dist σ S hS x] x) at this
    rwa [hn] at this
  · exact Nat.find_min (hS x) (m := m + 1) (by change m + 1 < dist σ S hS x; omega)

theorem nxt_succ {x : Ω} (h : ¬ S x) : nxt σ S hS x = nxt σ S hS (σ x) :=
  Subtype.ext (by simp only [nxt]; rw [dist_succ σ S hS h]; rfl)

variable (K : ℕ)

/-- Generators of the retract. -/
abbrev CE : Type := {y : {x // S x} × Bool // cycDeg y.2 < K}

def cE (x : {x // S x}) (b : Bool) : Ch (CE S K) := if h : cycDeg b < K then bs ⟨(x, b), h⟩ else 0

def cU : Mp (Ω × Bool) (CE S K) := lin fun x =>
  if x.2 then (if h : S x.1 then cE S K ⟨x.1, h⟩ true else 0) else cE S K (nxt σ S hS x.1) false

def cV : Mp (CE S K) (Ω × Bool) := lin fun y =>
  if y.1.2 then path σ y.1.1 (dist σ S hS (σ y.1.1) + 1) else bs (y.1.1.1, false)

def cDE : Mp (CE S K) (CE S K) := lin fun y =>
  if y.1.2 then cE S K (nxt σ S hS (σ y.1.1)) false - cE S K y.1.1 false else 0

def cH : Mp (Ω × Bool) (Ω × Bool) := lin fun x =>
  if x.2 then 0 else -path σ x.1 (dist σ S hS x.1)

variable {σ S hS K}

theorem cH_f (x : Ω) : cH σ S hS (bs (x, false)) = -path σ x (dist σ S hS x) := by simp [cH]
theorem cH_t (x : Ω) : cH σ S hS (bs (x, true)) = 0 := by simp [cH]
theorem cU_f (x : Ω) : cU σ S hS K (bs (x, false)) = cE S K (nxt σ S hS x) false := by simp [cU]
theorem cU_t (x : Ω) : cU σ S hS K (bs (x, true)) =
    if h : S x then cE S K ⟨x, h⟩ true else 0 := by simp [cU]
theorem cV_f (x : {x // S x}) (h : 1 < K) : cV σ S hS K (cE S K x false) = bs (x.1, false) := by
  rw [cE, dite_eq_left (show cycDeg false < K from h), cV, lin_single, one_smul]; rfl
theorem cV_t (x : {x // S x}) (h : 2 < K) :
    cV σ S hS K (cE S K x true) = path σ x (dist σ S hS (σ x) + 1) := by
  rw [cE, dite_eq_left (show cycDeg true < K from h), cV, lin_single, one_smul]; rfl
theorem cDE_f (x : {x // S x}) : cDE σ S hS K (cE S K x false) = 0 := by
  unfold cE; split_ifs <;> simp [cDE]
theorem cDE_t (x : {x // S x}) (h : 2 < K) : cDE σ S hS K (cE S K x true) =
    cE S K (nxt σ S hS (σ x)) false - cE S K x false := by
  rw [cE, dite_eq_left (show cycDeg true < K from h)]; simp [cDE]

theorem dom_cyc [Fintype Ω] {T : ℕ} (hT : ∀ x, dist σ S hS x < T) :
    Dom (dg cycDeg) (cycD σ) K (Fintype.card (CE S K)) (T + 2) := by
  refine Dom.intro (E := CE S K)
    { dE := cDE σ S hS K, u := cU σ S hS K, v := cV σ S hS K, h := cH σ S hS
      hu := fun c hc => hc.congr (cDE σ S hS K ∘ₗ cU σ S hS K) (cU σ S hS K ∘ₗ cycD σ) ?_
      hv := mp_apply_ext (f := cycD σ ∘ₗ cV σ S hS K) (g := cV σ S hS K ∘ₗ cDE σ S hS K) ?_
      low := fun c => Supp.map (p := fun _ => True) (fun _ _ => trivial) _ ?_
      hh := fun c hc => hc.congr (cycD σ ∘ₗ cH σ S hS + cH σ S hS ∘ₗ cycD σ)
        (LinearMap.id - cV σ S hS K ∘ₗ cU σ S hS K) ?_
      hl := ?_ } le_rfl ?_ ?_ ?_ ?_
  · rintro ⟨x, _ | _⟩ hx
    · simp [cU_f, cDE_f, cycD_f]
    · have hK : 2 < K := hx
      simp only [LinearMap.comp_apply, cU_t, cycD_t, map_sub, cU_f]
      split_ifs with h
      · rw [cDE_t _ hK, nxt_zero σ S hS ⟨x, h⟩]
      · rw [nxt_succ σ S hS h]; simp
  · rintro ⟨⟨x, _ | _⟩, hK⟩
    · simp [cV, cDE, cycD_f]
    · have hK : 2 < K := hK
      have e : bs (⟨(x, true), hK⟩ : CE S K) = cE S K x true := by rw [cE, dite_eq_left (show cycDeg true < K from hK)]
      simp only [LinearMap.comp_apply, e, cV_t _ hK, cDE_t _ hK, map_sub, cycD_path,
        cV_f _ (show 1 < K by omega)]
      rfl
  · rintro ⟨⟨x, _ | _⟩, hK⟩ -
    · simp only [cV, lin_single, one_smul, Bool.false_eq_true, ite_false]
      exact low_bs hK
    · simp only [cV, lin_single, one_smul, ite_true]
      exact (supp_path _ _ _).mono fun y hy => by change cycDeg y.2 < K; rw [hy]; exact hK
  · rintro ⟨x, _ | _⟩ hx
    · simp [cH_f, cycD_path, cycD_f, cU_f, cV_f _ (show 1 < K from hx), nxt]
    · have hK : 2 < K := hx
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, cH_t, map_zero, zero_add, cycD_t, map_sub, cH_f, cU_t]
      split_ifs with h
      · rw [cV_t _ hK, dist_zero σ S hS h, path_zero, path_succ]; abel
      · rw [dist_succ σ S hS h, path_succ]; simp
  · rintro ⟨x, _ | _⟩
    · rw [cH_f]; exact (supp_path _ _ _).neg.mono fun y hy => by simp [hy, cycDeg]
    · rw [cH_t]; exact Supp.zero
  · rintro ⟨⟨x, _ | _⟩, hK⟩
    · simp [cDE]
    · have : ∀ y, nrm (cE S K y false) ≤ 1 := fun y => by unfold cE; split_ifs <;> simp
      simp only [cDE, lin_single, one_smul, ite_true]
      exact (nrm_sub_le _ _).trans ((Nat.add_le_add (this _) (this _)).trans (by omega))
  · rintro ⟨x, _ | _⟩ -
    · rw [cU_f]; unfold cE; split_ifs <;> simp
    · rw [cU_t]; unfold cE; split_ifs <;> simp
  · rintro ⟨⟨x, _ | _⟩, hK⟩
    · simp [cV]
    · simp only [cV, lin_single, one_smul, ite_true]
      have := hT (σ x)
      exact (nrm_path _ _ _).trans (by omega)
  · rintro ⟨x, _ | _⟩ -
    · rw [cH_f, nrm_neg]; have := hT x; exact (nrm_path _ _ _).trans (by omega)
    · simp [cH_t]
end


section mark
open Function
variable {G : Type} [Group G] [Fintype Ω] (A : Act G Ω) (a : G)

def stp : Ω → Ω := A.sm a

theorem stp_it (n : ℕ) (x : Ω) : (stp A a)^[n] x = A.sm (a ^ n) x := by
  induction n with
  | zero => simp [A.one]
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', A.mul]; rfl

theorem per_pos (x : Ω) : 0 < minimalPeriod (stp A a) x :=
  minimalPeriod_pos_of_mem_periodicPts (Injective.mem_periodicPts (f := stp A a)
    (fun x y e => by simpa [stp] using congrArg (A.sm a⁻¹) e) x)

def cycAct : Act (Subgroup.zpowers a) Ω := A.res (Subgroup.zpowers a).subtype

def rep (x : Ω) : Ω := (cycAct A a).out ((cycAct A a).orb x)

theorem rep_it (n : ℕ) (x : Ω) : rep A a ((stp A a)^[n] x) = rep A a x := by
  unfold rep
  rw [stp_it, show A.sm (a ^ n) x = (cycAct A a).sm ⟨a ^ n, pow_mem (Subgroup.mem_zpowers a) n⟩ x
    from rfl, Act.orb_sm]

theorem rep_rep (x : Ω) : rep A a (rep A a x) = rep A a x := by simp [rep]

theorem exists_idx (x : Ω) : ∃ n, (stp A a)^[n] (rep A a x) = x := by
  obtain ⟨⟨g, hg⟩, e⟩ := (cycAct A a).orb_eq.1 ((cycAct A a).orb_out ((cycAct A a).orb x))
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  change A.sm (a ^ k) (rep A a x) = x at e
  set L := minimalPeriod (stp A a) (rep A a x) with hL
  have hL0 : 0 < L := per_pos A a _
  have hf : A.sm (a ^ (L : ℤ)) (rep A a x) = rep A a x := by
    rw [zpow_natCast, ← stp_it]; exact iterate_minimalPeriod
  have hz : ∀ z : ℤ, A.sm (a ^ ((L : ℤ) * z)) (rep A a x) = rep A a x := fun z => by
    rw [zpow_mul]
    exact (A.stab (rep A a x)).zpow_mem hf z
  refine ⟨(k % L).toNat, ?_⟩
  rw [stp_it, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  refine Eq.trans ?_ e
  conv_rhs => rw [← Int.emod_add_mul_ediv k L]
  rw [zpow_add, A.mul, hz]

def idx (x : Ω) : ℕ := Nat.find (exists_idx A a x)

theorem it_idx (x : Ω) : (stp A a)^[idx A a x] (rep A a x) = x := Nat.find_spec (exists_idx A a x)

def per (x : Ω) : ℕ := minimalPeriod (stp A a) (rep A a x)

theorem idx_lt (x : Ω) : idx A a x < per A a x :=
  lt_of_le_of_lt (Nat.find_min' (exists_idx A a x) (m := idx A a x % per A a x)
    (by rw [per, iterate_mod_minimalPeriod_eq]; exact it_idx A a x)) (Nat.mod_lt _ (per_pos A a _))

theorem idx_it (x : Ω) {n : ℕ} (hn : n < per A a x) : idx A a ((stp A a)^[n] (rep A a x)) = n :=
  iterate_injOn_Iio_minimalPeriod (f := stp A a) (x := rep A a x)
    (by simpa [per, rep_it, rep_rep] using idx_lt A a ((stp A a)^[n] (rep A a x))) hn
    (by simpa [rep_it, rep_rep] using it_idx A a ((stp A a)^[n] (rep A a x)))

def Mark (T : ℕ) (x : Ω) : Prop :=
  T ∣ idx A a x ∧ (idx A a x = 0 ∨ idx A a x + T ≤ per A a x)

theorem it_add_idx (x : Ω) (n : ℕ) :
    (stp A a)^[n] x = (stp A a)^[(idx A a x + n) % per A a x] (rep A a x) := by
  rw [per, iterate_mod_minimalPeriod_eq, add_comm, iterate_add_apply, it_idx]

theorem exists_mark {T : ℕ} (hT : 1 ≤ T) (x : Ω) : ∃ n < 2 * T, Mark A a T ((stp A a)^[n] x) := by
  have hi := idx_lt A a x
  set i := idx A a x
  set L := per A a x
  have key : ∀ n, Mark A a T ((stp A a)^[n] x) ↔ T ∣ (i + n) % L ∧
      ((i + n) % L = 0 ∨ (i + n) % L + T ≤ L) := fun n => by
    rw [it_add_idx, Mark, idx_it A a x (Nat.mod_lt _ (by change 0 < per A a x; omega))]
    simp only [per, rep_it, rep_rep]; rfl
  have h1 := Nat.div_add_mod i T
  have h2 := Nat.mod_lt i hT
  by_cases h : i % T = 0 ∧ (i = 0 ∨ i + T ≤ L)
  · exact ⟨0, by omega, (key 0).2 (by rw [add_zero, Nat.mod_eq_of_lt hi]; exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩)⟩
  by_cases h' : i + (T - i % T) + T ≤ L
  · refine ⟨T - i % T, by omega, (key _).2 ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨⟨i / T + 1, by rw [mul_add]; omega⟩, .inr h'⟩
  · refine ⟨L - i, by omega, (key _).2 ?_⟩
    rw [Nat.add_sub_cancel' hi.le, Nat.mod_self]; simp

theorem card_mark {T : ℕ} (hT : 1 ≤ T) :
    (Fintype.card {x // Mark A a T x} : ℝ) ≤ beta {a} A T := by
  let P : {x // Mark A a T x} → Prop := fun x => per A a x < T
  rw [← Fintype.card_congr (Equiv.sumCompl P), Fintype.card_sum, Nat.cast_add, beta,
    Finset.sum_singleton, add_comm]
  gcongr
  · rw [le_div_iff₀ (by exact_mod_cast hT)]
    have : Fintype.card ({x // ¬ P x} × Fin T) ≤ Fintype.card Ω := by
      refine Fintype.card_le_of_injective (fun y => (stp A a)^[y.2.1] y.1.1.1) ?_
      have full : ∀ y : {x // ¬ P x}, idx A a y.1.1 + T ≤ per A a y.1.1 := fun y =>
        y.1.2.2.elim (fun e => by rw [e, zero_add]; exact not_lt.1 y.2) id
      have spec : ∀ (y : {x // ¬ P x}) (i : Fin T), rep A a ((stp A a)^[i.1] y.1.1) = rep A a y.1.1 ∧
          idx A a ((stp A a)^[i.1] y.1.1) = idx A a y.1.1 + i := fun y i => by
        have : idx A a y.1.1 + i < per A a y.1.1 := by have := full y; have := i.2; omega
        refine ⟨rep_it A a _ _, ?_⟩
        rw [it_add_idx, Nat.mod_eq_of_lt this, idx_it A a _ this]
      rintro ⟨y, i⟩ ⟨y', i'⟩ e
      simp only at e
      obtain ⟨r1, i1⟩ := spec y i
      obtain ⟨r2, i2⟩ := spec y' i'
      rw [e, r2] at r1; rw [e, i2] at i1
      obtain ⟨c, hc⟩ := y.1.2.1
      obtain ⟨c', hc'⟩ := y'.1.2.1
      have q : ∀ c (i : Fin T), (T * c + i) / T = c ∧ (T * c + i) % T = i := fun c i =>
        ⟨by rw [Nat.mul_add_div hT, Nat.div_eq_of_lt i.2, add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]⟩
      rw [hc, hc'] at i1
      have := congrArg (· / T) i1
      simp only [(q _ _).1] at this
      have hy : idx A a y.1.1 = idx A a y'.1.1 := by rw [hc, hc', this]
      have hii : i = i' := Fin.ext (by omega)
      subst hii
      congr 1
      apply Subtype.ext; apply Subtype.ext
      rw [← it_idx A a y.1.1, ← it_idx A a y'.1.1, r1, hy]
    rw [Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast this
  · rw [← Fintype.card_subtype]
    refine Fintype.card_le_of_injective (fun y => (⟨y.1.1, per A a y.1.1, per_pos A a _, y.2, ?_⟩ :
      {x // Short A a T x})) fun y y' e => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e))
    rw [← stp_it, it_add_idx, Nat.add_mod_right, Nat.mod_eq_of_lt (idx_lt A a _), it_idx]

theorem cheap_cyc (ha : ¬ IsOfFinOrder a) (d : Mp (G × Bool) (G × Bool))
    (hd : ∀ {Ω : Type} (A : Act G Ω), evM A d = cycD (stp A a)) (K : ℕ) : CheapF cycDeg d K := by
  refine CheapF.intro {a} (by simpa using ha) 2 (by norm_num) _
    (((PolyB.const 2).mul .id).add (.const 2)) fun T hT Ω _ A => ?_
  have hS : ∀ x, ∃ n, Mark A a T ((stp A a)^[n] x) := fun x =>
    (exists_mark A a hT x).imp fun _ h => h.2
  rw [hd]
  refine (dom_cyc (σ := stp A a) (S := Mark A a T) (hS := hS) (K := K) (T := 2 * T) fun x => ?_).mono
    ?_ le_rfl
  · obtain ⟨n, hn, h⟩ := exists_mark A a hT x
    exact lt_of_le_of_lt (Nat.find_min' _ h) hn
  · have : Fintype.card (CE (Mark A a T) K) ≤ 2 * Fintype.card {x // Mark A a T x} := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (card_mark A a hT) (by norm_num))
    exact_mod_cast this

end mark

end
end CheapRebuilding
