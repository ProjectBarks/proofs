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

public import ThinPart.OrbitGeom.TRz
public import ThinPart.OrbitGeom.TMass

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open scoped Classical

noncomputable section

open AddSubgroup
open OrbitGeom.Tor (pure)

variable {G M N X Y Ω ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [MulAction G X]
  [Fintype X] [MulAction G Y] [Fintype Y] [MulAction G Ω] [Fintype Ω] [Fintype ι]

/-- The coordinates of a tensor. -/
def crd (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    (X → M) →+ (Fin (finrank ℤ M) → X → ℤ) :=
  AddMonoidHom.mk' (fun f j => ctr (co (bas M) j) f) fun _ _ => funext fun _ => map_add _ _ _

theorem idx_tinv_le (a : Act G M) {Z Z' : AddSubgroup (X → ℤ)} (h : Z'.relIndex Z ≠ 0) :
    IdxLe (tinv a Z') (tinv a Z) (Z'.relIndex Z ^ finrank ℤ M) := by
  refine IdxLe.of_map (crd M) (T' := pi Set.univ fun _ => Z') (S' := pi Set.univ fun _ => Z)
    ?_ (fun f hf j _ => hf.1 (co (bas M) j)) fun f hf h' =>
      ⟨(mem_ten_iff (bas M)).2 fun j => h' j (Set.mem_univ j), hf.2⟩
  rw [IdxLe, idx_pi, Fintype.card_fin]; exact ⟨pow_ne_zero _ h, le_rfl⟩

/-- Honest projections of an internal direct sum, extended up to nothing on the sum. -/
theorem isum_split {S I J : AddSubgroup (X → ℤ)} (H : ISum S I J) {f : X → M}
    (hf : f ∈ ten S M) : ∃ u ∈ ten I M, ∃ v ∈ ten J M, u + v = f := by
  let d : Fin (finrank ℤ M) → I × J := fun j => H.equiv.symm ⟨_, hf (co (bas M) j)⟩
  refine ⟨∑ j, pure (d j).1.1 (bas M j), sum_mem fun j _ => pure_mem (d j).1.2 _,
    ∑ j, pure (d j).2.1 (bas M j), sum_mem fun j _ => pure_mem (d j).2.2 _, ?_⟩
  rw [← sum_add_distrib]
  conv_rhs => rw [expand (bas M) f]
  refine sum_congr rfl fun j _ => ?_
  have e : (d j).1.1 + (d j).2.1 = ctr (co (bas M) j) f :=
    congrArg Subtype.val (H.equiv.apply_symm_apply _)
  rw [← e]; ext x; exact (add_smul _ _ _).symm

theorem isum_ten {S I J : AddSubgroup (X → ℤ)} (H : ISum S I J) :
    ISum (ten S M) (ten I M) (ten J M) := by
  refine ⟨le_antisymm (sup_le (ten_mono H.le₁) (ten_mono H.le₂)) fun f hf => ?_,
    fun f h1 h2 => ext_ctr fun l => (H.disj _ (h1 l) (h2 l)).trans (map_zero _).symm⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := isum_split H hf
  exact add_mem_sup hu hv

theorem isum_tinv (a : Act G M) {S I J : AddSubgroup (X → ℤ)} (hI : Stb G I) (hJ : Stb G J)
    (H : ISum S I J) : ISum (tinv a S) (tinv a I) (tinv a J) := by
  have T := isum_ten (M := M) H
  refine ⟨le_antisymm (sup_le (tinv_mono a H.le₁) (tinv_mono a H.le₂)) fun f hf => ?_,
    fun f h1 h2 => T.disj f h1.1 h2.1⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := isum_split H hf.1
  have key : ∀ g, a.diag X g u = u := fun g => by
    have e := hf.2 g trivial
    rw [map_add] at e
    refine sub_eq_zero.1 (T.disj _ (sub_mem (stable_ten a hI g u hu) hu) ?_)
    rw [show a.diag X g u - u = v - a.diag X g v by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]]
    exact sub_mem hv (stable_ten a hJ g v hv)
  refine add_mem_sup ⟨hu, fun g _ => key g⟩ ⟨hv, fun g hg => ?_⟩
  have e := hf.2 g hg
  rwa [map_add, key, add_right_inj] at e

theorem h_isum {a : Act G N} (E : Emb a ι) {S I J : AddSubgroup (X → ℤ)} (hI : Stb G I)
    (hJ : Stb G J) (H : ISum S I J) : E.h S = E.h I * E.h J := by
  have T := isum_tinv a hI hJ H
  have U := isum_tinv (fact G ι) hI hJ H
  refine U.idx ⟨?_, fun x h1 h2 => U.disj x (E.lo_le I h1) (E.lo_le J h2)⟩ (E.lo_le I) (E.lo_le J)
  rw [Emb.lo, Emb.lo, Emb.lo, ← AddSubgroup.map_sup, T.eq]

theorem reg_isum (R : Rz G Ω M) {S I J : AddSubgroup (X → ℤ)} (hI : Stb G I) (hJ : Stb G J)
    (H : ISum S I J) : reg R S = reg R I * reg R J :=
  rv_isum (isum_tinv _ hI hJ H) (isum_tinv _ hI hJ H) (R.cmp (H.eq ▸ stb_sup hI hJ))
    (R.cmp hI) (R.cmp hJ)

theorem log_le_mul_log {i n k : ℕ} (h : i ≠ 0 ∧ i ≤ n ^ k) : log i ≤ k * log n := by
  rw [← log_pow, ← Nat.cast_pow]
  exact log_le_log (Nat.cast_pos.2 h.1.bot_lt) (Nat.cast_le.2 h.2)

theorem abs_log_sub_le {x y : ℝ} {i j k n : ℕ} (hx : 0 < x) (hy : 0 < y) (hi : i ≠ 0 ∧ i ≤ n ^ k)
    (hj : j ≠ 0 ∧ j ≤ n ^ k) (e : i * x = j * y) : |log x - log y| ≤ k * log n := by
  have hi' : (0 : ℝ) < i := Nat.cast_pos.2 hi.1.bot_lt
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj.1.bot_lt
  have e' := congrArg log e
  rw [log_mul hi'.ne' hx.ne', log_mul hj'.ne' hy.ne'] at e'
  rw [abs_le]
  constructor <;> linarith [log_le_mul_log hi, log_le_mul_log hj, log_natCast_nonneg i,
    log_natCast_nonneg j]

theorem reg_cmp (R : Rz G Ω M) {Z Z' : AddSubgroup (X → ℤ)} (hZ : Stb G Z) (hZ' : Stb G Z')
    (hle : Z' ≤ Z) (h0 : Z'.relIndex Z ≠ 0) :
    |log (reg R Z') - log (reg R Z)| ≤
      ((finrank ℤ M + finrank ℤ (Ω → ℤ) : ℕ) : ℝ) * log (Z'.relIndex Z) :=
  abs_log_sub_le (R.reg_pos hZ') (R.reg_pos hZ)
    ((idx_tinv_le (pact G Ω ℤ) h0).mono (Nat.pow_le_pow_right h0.bot_lt (Nat.le_add_left _ _)))
    ((idx_tinv_le R.a h0).mono (Nat.pow_le_pow_right h0.bot_lt (Nat.le_add_right _ _)))
    (R.reg_idx hZ hle h0)

theorem h_pos {a : Act G N} (E : Emb a ι) (Z : AddSubgroup (X → ℤ)) : (0 : ℝ) < E.h Z :=
  Nat.cast_pos.2 (E.h_ne_zero Z).bot_lt

/-- The logarithmic regulator as a mass. -/
def regMass (R : Rz G Ω M) : Mass G where
  μ Z := log (reg R Z)
  K := (finrank ℤ M + finrank ℤ (Ω → ℤ) : ℕ)
  K0 := Nat.cast_nonneg _
  add hI hJ H := by rw [reg_isum R hI hJ H, log_mul (R.reg_pos hI).ne' (R.reg_pos hJ).ne']
  map hZ hf hi := by
    obtain ⟨n, hn, I, e⟩ := exists_iso hZ hf hi
    rw [← e, R.reg_map I hn hZ]
  cmp := reg_cmp R

/-- The sum of two masses. -/
def addMass (m m' : Mass G) : Mass G where
  μ Z := m.μ Z + m'.μ Z
  K := m.K + m'.K
  K0 := add_nonneg m.K0 m'.K0
  add hI hJ H := by rw [m.add hI hJ H, m'.add hI hJ H]; ring
  map hZ hf hi := by rw [m.map hZ hf hi, m'.map hZ hf hi]
  cmp hZ hZ' hle h0 := by
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (m.cmp hZ hZ' hle h0) (m'.cmp hZ hZ' hle h0))

/-- The logarithmic class number as a mass. -/
def hMass {a : Act G N} (E : Emb a ι) {c : ℕ} (ha : Good a (Fintype.card ι) c) : Mass G where
  μ Z := log (E.h Z)
  K := kloss G c
  K0 := Nat.cast_nonneg _
  add hI hJ H := by rw [h_isum E hI hJ H, Nat.cast_mul, log_mul (h_pos E _).ne' (h_pos E _).ne']
  map hZ hf hi := by
    obtain ⟨n, hn, I, e⟩ := exists_iso hZ hf hi
    rw [← e, E.h_map I hn]
  cmp {X} _ _ {Z Z'} hZ hZ' hle h0 := by
    obtain ⟨c1, c2⟩ := E.h_cmp ha hZ hZ' hle h0
    have hp : 0 < Z'.relIndex Z ^ kloss G c := pow_pos h0.bot_lt _
    have k1 := log_le_mul_log ⟨hp.ne', le_rfl⟩
    have k2 := log_le_log (h_pos E Z) (Nat.cast_le.2 c1)
    have k3 := log_le_log (h_pos E Z') (Nat.cast_le.2 c2)
    rw [Nat.cast_mul, log_mul (h_pos E _).ne' (Nat.cast_pos.2 hp).ne'] at k2 k3
    rw [abs_le]; constructor <;> linarith

end

end Shared.Tm
