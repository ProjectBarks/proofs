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

public import CubicKernel.Base
public import CubicKernel.Abelian.Rank

@[expose] public section

/-!
# Choosing a vector moved along both axes of the unipotent group
-/

set_option linter.unusedSectionVars false

namespace CubicKernel.Layers.AB

open CubicKernel.Defs CubicKernel.Core Module Finset

noncomputable section

variable {v : Place} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ## Generalities -/

/-- The vectors fixed by every operator in a family. -/
def fixAll {ι : Type*} (S : ι → End F V) (P : ι → Prop) : Submodule F V :=
  ⨅ i : {i // P i}, fixedBy (S i)

theorem mem_fixAll {ι : Type*} {S : ι → End F V} {P : ι → Prop} {z : V} :
    z ∈ fixAll S P ↔ ∀ i, P i → S i z = z := by
  simp [fixAll, mem_fixedBy]

theorem pow_mem_sub {U : End F V} {Y : Submodule F V} (hY : ∀ w ∈ Y, U w ∈ Y) {z : V}
    (hz : z ∈ Y) (i : ℕ) : (U ^ i) z ∈ Y := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ', End.mul_apply]; exact hY _ ih

theorem nrm_mem {U : End F V} {Y : Submodule F V} (hY : ∀ w ∈ Y, U w ∈ Y) {z : V}
    (hz : z ∈ Y) (p : ℕ) : nrm U p z ∈ Y := by
  rw [nrm_apply]; exact sum_mem fun i _ => pow_mem_sub hY hz i

theorem pur_mem {U : End F V} {Y : Submodule F V} (hY : ∀ w ∈ Y, U w ∈ Y) {z : V}
    (hz : z ∈ Y) (p : ℕ) : pur U p z ∈ Y := sub_mem (Y.smul_mem _ hz) (nrm_mem hY hz p)

theorem nrm_intertwine {S U U' : End F V} (h : ∀ w, U (S w) = S (U' w)) (p : ℕ) (w : V) :
    nrm U p (S w) = S (nrm U' p w) := by
  have : ∀ i, (U ^ i) (S w) = S ((U' ^ i) w) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih, h]
  rw [nrm_apply, nrm_apply, map_sum]
  exact sum_congr rfl fun i _ => this i

theorem nrm_pur_comm {S U : End F V} (h : ∀ w, U (S w) = S (U w)) (p : ℕ) {z : V}
    (hz : nrm U p z = 0) : nrm U p (pur S p z) = 0 := by
  have hc : ∀ w, nrm U p (S w) = S (nrm U p w) := fun w => nrm_intertwine h p w
  rw [pur, map_sub, map_smul, nrm_comm (S := nrm U p) (U := S) hc, hz,
 map_zero, smul_zero, sub_zero]

theorem nrm_congr {U U' : End F V} {z : V} (h : ∀ i, U ((U' ^ i) z) = U' ((U' ^ i) z)) (p : ℕ) :
    nrm U p z = nrm U' p z := by
  have : ∀ i, (U ^ i) z = (U' ^ i) z := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih, h]
  rw [nrm_apply, nrm_apply]
  exact sum_congr rfl fun i _ => this i

theorem rep_comm {G : Type*} [Group G] (ρ : Representation F G V) {g h : G} (hc : Commute g h)
    (z : V) : ρ g (ρ h z) = ρ h (ρ g z) := by rw [← rep_mul, ← rep_mul, hc.eq]

theorem rep_swap {G : Type*} [Group G] (ρ : Representation F G V) {g h g' h' : G}
    (e : g * h = g' * h') (z : V) : ρ g (ρ h z) = ρ g' (ρ h' z) := by rw [← rep_mul, e, rep_mul]

/-! ## The unipotent action -/

variable (ρ : Representation F (G3 v) V)

/-- The action of the unipotent group. -/
def unT (x : Kv v × Kv v) : End F V := ρ (un x)

theorem unT_add (x y : Kv v × Kv v) (z : V) : unT ρ (x + y) z = unT ρ x (unT ρ y z) := by
  rw [unT, un_add, rep_mul]; rfl

theorem unT_pow (x : Kv v × Kv v) (i : ℕ) (z : V) : (unT ρ x ^ i) z = unT ρ (i • x) z := by
  rw [unT, unT, un_nsmul, map_pow]

theorem unT_comm (x y : Kv v × Kv v) (z : V) : unT ρ x (unT ρ y z) = unT ρ y (unT ρ x z) :=
  rep_comm ρ (un_commute x y) z

/-- The vectors fixed by `un (p^N ℤ_v)²`. -/
def fixU (N : ℕ) : Submodule F V := fixAll (unT ρ) (Dp2 N)

variable {ρ}

theorem mem_fixU {N : ℕ} {z : V} : z ∈ fixU ρ N ↔ ∀ x, Dp2 N x → unT ρ x z = z := mem_fixAll

theorem acts_fixU (N : ℕ) : Acts (fixU ρ N) (unT ρ) N where
  mem x _ z hz := mem_fixU.2 fun y hy => by rw [unT_comm, mem_fixU.1 hz y hy]
  add := unT_add ρ
  fix _ hx _ hz := mem_fixU.1 hz _ hx

theorem acts_of_le {Zs : Submodule F V} {N : ℕ} (hle : Zs ≤ fixU ρ N)
    (hm : ∀ x, Dp2 0 x → ∀ z ∈ Zs, unT ρ x z ∈ Zs) : Acts Zs (unT ρ) N :=
  ⟨hm, unT_add ρ, fun x hx z hz => mem_fixU.1 (hle hz) x hx⟩

theorem exists_nsmul_ax {n : ℕ} {x : Kv v × Kv v} (hx : Dp2 n x) :
    ∃ i j : ℕ, Dp2 (n + 1) (x - (i • ax1 v n + j • ax2 v n)) := by
  obtain ⟨a, ha, e1⟩ := Dp.iff.1 hx.1
  obtain ⟨b, hb, e2⟩ := Dp.iff.1 hx.2
  obtain ⟨i, hi⟩ := exists_nat_near ha 1
  obtain ⟨j, hj⟩ := exists_nat_near hb 1
  refine ⟨i, j, ?_, ?_⟩
  · convert (Dp.self (v := v) n).mul hi using 1
    simp [ax1, ax2, e1]; ring
  · convert (Dp.self (v := v) n).mul hj using 1
    simp [ax1, ax2, e2]; ring

theorem fix_of_ax {n : ℕ} {z : V} (hz : z ∈ fixU ρ (n + 1)) (h1 : unT ρ (ax1 v n) z = z)
    (h2 : unT ρ (ax2 v n) z = z) : z ∈ fixU ρ n := mem_fixU.2 fun x hx => by
  obtain ⟨i, j, hij⟩ := exists_nsmul_ax hx
  rw [(acts_fixU _).congr hij hz, unT_add, ← unT_pow, ← unT_pow, pow_fixed h2, pow_fixed h1]

/-! ## Levi elements -/

theorem un_mul_levi {K : Type*} [Field K] {c d : K} (h : c * d = 0) (x : K × K) :
    un x * levi c d h = levi c d h * un (x.1 + c * x.2, x.2 + d * x.1) := by
  rw [levi_mul_un]; congr 2
  ext
  · simp; linear_combination x.1 * h
  · simp; linear_combination x.2 * h

theorem unT_levi {c d : Kv v} (h : c * d = 0) (x : Kv v × Kv v) (z : V) :
    unT ρ x (ρ (levi c d h) z) = ρ (levi c d h) (unT ρ (x.1 + c * x.2, x.2 + d * x.1) z) :=
  rep_swap ρ (un_mul_levi h x) z

theorem levi_mem_fixU {c d : Kv v} (hc : c ∈ Ov v) (hd : d ∈ Ov v) (h : c * d = 0) {N : ℕ}
    {z : V} (hz : z ∈ fixU ρ N) : ρ (levi c d h) z ∈ fixU ρ N := mem_fixU.2 fun x hx => by
  have : Dp2 N (x.1 + c * x.2, x.2 + d * x.1) :=
    ⟨hx.1.add (hx.2.mul_left hc), hx.2.add (hx.1.mul_left hd)⟩
  rw [unT_levi, mem_fixU.1 hz _ this]

theorem rep_ne_zero {G : Type*} [Group G] (ρ : Representation F G V) (g : G) {z : V}
    (hz : z ≠ 0) : ρ g z ≠ 0 := fun h => hz (rep_inj ρ g (h.trans (map_zero _).symm))

/-! ## The seed -/

variable (ρ) in
/-- A nonzero vector fixed by `un (p^{n+1} ℤ_v)²` and pure along both axes at depth `n`. -/
structure IsSeed (n : ℕ) (z : V) : Prop where
  ne : z ≠ 0
  fix : z ∈ fixU ρ (n + 1)
  one : nrm (unT ρ (ax1 v n)) v.prime z = 0
  two : nrm (unT ρ (ax2 v n)) v.prime z = 0

theorem nrm_add_of_fixed {x y : Kv v × Kv v} {z : V} (hy : unT ρ y z = z) (p : ℕ) :
    nrm (unT ρ (x + y)) p z = nrm (unT ρ x) p z := nrm_congr (fun i => by
  rw [unT_add, unT_pow, unT_comm ρ y, hy]) p

theorem exists_seed_of_fix (hp : (v.prime : F) ≠ 0) {n : ℕ} {z : V} (hz : z ∈ fixU ρ (n + 1))
    (hz' : z ∉ fixU ρ n) : ∃ w, IsSeed ρ n w := by
  have hA := acts_fixU (ρ := ρ) (n + 1)
  have a1 : Dp2 0 (ax1 v n) := (ax1_mem n).mono (Nat.zero_le _)
  have a2 : Dp2 0 (ax2 v n) := (ax2_mem n).mono (Nat.zero_le _)
  -- arrange that the first axis moves
  obtain ⟨z₁, hz₁, hm⟩ : ∃ z₁ ∈ fixU ρ (n + 1), unT ρ (ax1 v n) z₁ ≠ z₁ := by
    by_cases h1 : unT ρ (ax1 v n) z = z
    · have h2 : unT ρ (ax2 v n) z ≠ z := fun h2 => hz' (fix_of_ax hz h1 h2)
      refine ⟨_, levi_mem_fixU (zero_mem _) (one_mem _) (zero_mul 1) hz, fun e => h2 ?_⟩
      rw [unT_levi, show ((ax1 v n).1 + 0 * (ax1 v n).2, (ax1 v n).2 + 1 * (ax1 v n).1) =
        ax2 v n + ax1 v n by ext <;> simp [ax1, ax2], unT_add, h1] at e
      exact rep_inj ρ _ e
    · exact ⟨z, hz, h1⟩
  have hp1 := hA.pow_p (ax1_mem n) hz₁
  set w := pur (unT ρ (ax1 v n)) v.prime z₁
  have hw : w ∈ fixU ρ (n + 1) := pur_mem (hA.mem _ a1) hz₁ _
  have hw0 : w ≠ 0 := pur_ne_zero hp1 hp hm
  have hw1 : nrm (unT ρ (ax1 v n)) v.prime w = 0 := nrm_pur hp1
  by_cases h2 : unT ρ (ax2 v n) w = w
  · refine ⟨_, rep_ne_zero ρ _ hw0, levi_mem_fixU (one_mem _) (zero_mem _) (mul_zero 1) hw,
      ?_, ?_⟩
    · rw [nrm_intertwine (U' := unT ρ (ax1 v n)) (fun u => by
        rw [unT_levi]; congr 3; ext <;> simp [ax1]), hw1, map_zero]
    · rw [nrm_intertwine (U' := unT ρ (ax1 v n + ax2 v n)) (fun u => by
        rw [unT_levi]; congr 3; ext <;> simp [ax1, ax2]), nrm_add_of_fixed h2, hw1, map_zero]
  · have hp2 := hA.pow_p (ax2_mem n) hw
    exact ⟨_, pur_ne_zero hp2 hp h2, pur_mem (hA.mem _ a2) hw _,
      nrm_pur_comm (unT_comm ρ _ _) _ hw1, nrm_pur hp2⟩

/-! ## Translation by the cocharacter -/

theorem unT_bb (e : ℕ) (x : Kv v × Kv v) (z : V) :
    unT ρ (pp v (3 * e) • x) (ρ (bb v e) z) = ρ (bb v e) (unT ρ x z) :=
  (rep_swap ρ (bb_mul_un e x) z).symm

theorem bb_mem_fixU (e : ℕ) {N : ℕ} {z : V} (hz : z ∈ fixU ρ N) :
    ρ (bb v e) z ∈ fixU ρ (3 * e + N) := mem_fixU.2 fun x hx => by
  have hx' := (dp2_inv_smul_iff (m := 3 * e)).2 hx
  rw [← smul_inv_smul₀ (pp_ne (v := v) (3 * e)) x, unT_bb, mem_fixU.1 hz _ hx']

theorem IsSeed.bb {n : ℕ} {z : V} (h : IsSeed ρ n z) (e : ℕ) :
    IsSeed ρ (3 * e + n) (ρ (bb v e) z) := by
  refine ⟨rep_ne_zero ρ _ h.ne, show _ ∈ fixU ρ (3 * e + (n + 1)) from bb_mem_fixU e h.fix, ?_, ?_⟩

  · rw [← (ax_smul (3 * e) n).1, nrm_intertwine (unT_bb e _), h.one, map_zero]
  · rw [← (ax_smul (3 * e) n).2, nrm_intertwine (unT_bb e _), h.two, map_zero]

theorem exists_dp_smul (x : Kv v) : ∃ m, ∀ k, m ≤ k → Dp v 0 (pp v k * x) := by
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_Ov v x
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pp_add, mul_assoc]
  exact (Dp.zero_iff.2 hm).mul_left (pp_mem j)

/-- **Choice of the seed.** -/
theorem exists_seed (hp : (v.prime : F) ≠ 0)
    (hsm : ∀ z, ∃ a, ∀ g ∈ Cg v a, ρ g z = z) {x : Kv v × Kv v} {z : V}
    (hx : unT ρ x z ≠ z) : ∃ n w, IsSeed ρ n w := by
  classical
  obtain ⟨m₁, h₁⟩ := exists_dp_smul x.1
  obtain ⟨m₂, h₂⟩ := exists_dp_smul x.2
  set e := m₁ + m₂
  have hxe : Dp2 0 (pp v (3 * e) • x) := ⟨h₁ _ (by omega), h₂ _ (by omega)⟩
  obtain ⟨a, ha⟩ := hsm (ρ (bb v e) z)
  have hex : ∃ i, ρ (bb v e) z ∈ fixU ρ i := ⟨a, mem_fixU.2 fun y hy => ha _ (un_mem_Cg.2 hy)⟩
  have h0 : ρ (bb v e) z ∉ fixU ρ 0 := fun h => hx (rep_inj ρ (bb v e) (by
    rw [← unT_bb]; exact mem_fixU.1 h _ hxe))

  have hi := Nat.find_spec hex
  rcases hn : Nat.find hex with _ | n
  · exact absurd (hn ▸ hi) h0
  · rw [hn] at hi
    exact ⟨n, exists_seed_of_fix hp hi (Nat.find_min hex (by omega))⟩

end

end CubicKernel.Layers.AB
