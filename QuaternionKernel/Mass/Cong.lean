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

public import QuaternionKernel.Mass.Places
public import QuaternionKernel.Mass.Squarefree

/-!
# The congruences of Proposition 19

`Pls` records the fixed finite places. At `v ∈ Sf` the parameter `z` is a unit and `A` is
deep; at `v ∈ Q0` it has order one; at every other place of `T0 ∪ Qv`, `F ≡ 1` modulo a
power of `v` that forces `F` to be a square in `k_v`.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain Ideal

set_option linter.style.openClassical false
open Classical

/-- The fixed finite places of the family. -/
structure Pls (K : Type) [Field K] [NumberField K] where
  /-- Finite places of `S`. -/
  Sf : Finset (Pl K)
  /-- The fixed set `T₀`. -/
  T0 : Finset (Pl K)
  /-- Places where `z` has order one. -/
  Q0 : Finset (Pl K)
  /-- The admissible set. -/
  Qv : Finset (Pl K)
  Sf_sub : Sf ⊆ T0
  Q0_sub : ∀ v ∈ Q0, v ∈ T0 ∧ v ∉ Sf
  Qv_out : ∀ v ∈ Qv, v ∉ T0

/-- `h = A + c² z`. -/
def cof {K : Type} [Field K] (A c z : 𝓞 K) : 𝓞 K := A + c ^ 2 * z

/-- `F = z h`. -/
def radicand {K : Type} [Field K] (A c z : 𝓞 K) : 𝓞 K := z * cof A c z

/-- `F` is congruent to the square of a unit modulo `v ^ depth v`. -/
def NearSq {K : Type} [Field K] [NumberField K] (v : Pl K) (F : 𝓞 K) : Prop :=
  ∃ y : 𝓞 K, y ∉ v.asIdeal ∧ F - y ^ 2 ∈ v.asIdeal ^ depth v

theorem NearSq.notMem {K : Type} [Field K] [NumberField K] {v : Pl K} {F : 𝓞 K}
    (h : NearSq v F) : F ∉ v.asIdeal :=
  let ⟨_, hy, h⟩ := h; notMem_of_sub_mem (pow_notMem hy 2) (mem_of_mem_depth h)

/-- The criterion `ord (F - y²) > ord F + 2 ord 2`. -/
theorem NearSq.val_lt {K : Type} [Field K] [NumberField K] {v : Pl K} {F : 𝓞 K}
    (h : NearSq v F) : ∃ y : K, v.valuation K ((F : K) - y ^ 2) <
      v.valuation K (4 * (F : K)) := by
  obtain ⟨y, hy, hc⟩ := h
  refine ⟨y, ?_⟩
  have hF : F ∉ v.asIdeal := NearSq.notMem ⟨y, hy, hc⟩
  have e1 : (F : K) - (y : K) ^ 2 = ((F - y ^ 2 : 𝓞 K) : K) := by simp
  have e2 : (4 : K) * (F : K) = ((4 * F : 𝓞 K) : K) :=
    (by rw [map_mul, map_ofNat] : (algebraMap (𝓞 K) K) (4 * F) = _).symm
  rw [e1, e2, v.valuation_of_algebraMap, v.valuation_of_algebraMap, map_mul,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hF, mul_one]
  exact val_lt_four hc

theorem NearSq.res {K : Type} [Field K] [NumberField K] {v : Pl K} {F : 𝓞 K}
    (h : NearSq v F) : ∃ y : 𝓞 K, y * y - F ∈ v.asIdeal := by
  obtain ⟨y, -, hc⟩ := h
  exact ⟨y, by rw [← sq]; simpa using neg_mem (mem_of_mem_depth hc)⟩

namespace Pls

variable {K : Type} [Field K] [NumberField K] (P : Pls K)

/-- `T₀ ∪ Qv`. -/
noncomputable def all : Finset (Pl K) := P.T0 ∪ P.Qv

/-- `(T₀ ∪ Qv) \ S_f`. -/
noncomputable def outer : Finset (Pl K) := P.all \ P.Sf

/-- The modulus `M`. -/
noncomputable def M : Ideal (𝓞 K) := ppow P.all depth

/-- The fixed factor of `(c)`. -/
noncomputable def M0 : Ideal (𝓞 K) := ppow P.outer depth

/-- `q₀`. -/
noncomputable def q0 : Ideal (𝓞 K) := ppow P.Q0 fun _ => 1

theorem mem_all {v : Pl K} : v ∈ P.all ↔ v ∈ P.T0 ∨ v ∈ P.Qv := Finset.mem_union

theorem mem_outer {v : Pl K} : v ∈ P.outer ↔ v ∈ P.all ∧ v ∉ P.Sf := Finset.mem_sdiff

theorem Sf_all {v : Pl K} (hv : v ∈ P.Sf) : v ∈ P.all := P.mem_all.2 (Or.inl (P.Sf_sub hv))

theorem Qv_all {v : Pl K} (hv : v ∈ P.Qv) : v ∈ P.all := P.mem_all.2 (Or.inr hv)

theorem Qv_not_Sf {v : Pl K} (hv : v ∈ P.Qv) : v ∉ P.Sf := fun h => P.Qv_out v hv (P.Sf_sub h)

theorem Qv_not_Q0 {v : Pl K} (hv : v ∈ P.Qv) : v ∉ P.Q0 := fun h =>
  P.Qv_out v hv (P.Q0_sub v h).1

theorem M_ne_bot : P.M ≠ ⊥ := ppow_ne_bot _ _

theorem M0_ne_bot : P.M0 ≠ ⊥ := ppow_ne_bot _ _

theorem q0_ne_bot : P.q0 ≠ ⊥ := ppow_ne_bot _ _

theorem M_le_iff {v : Pl K} : P.M ≤ v.asIdeal ↔ v ∈ P.all := by
  rw [M, ppow_le_iff]; simp [depth]

theorem q0_le_iff {v : Pl K} : P.q0 ≤ v.asIdeal ↔ v ∈ P.Q0 := by
  rw [q0, ppow_le_iff]; simp

/-- Conditions on the pair `(A, c)`. -/
structure Pair (A c : 𝓞 K) : Prop where
  A_ne : A ≠ 0
  c_ne : c ≠ 0
  A_supp : ∀ v : Pl K, A ∈ v.asIdeal → v ∈ P.Sf
  A_deep : ∀ v ∈ P.Sf, A ∈ v.asIdeal ^ depth v
  c_out : ∀ v ∈ P.Sf, c ∉ v.asIdeal
  c_in : ∀ v ∈ P.outer, c ∈ v.asIdeal ^ depth v

/-- What holds for every `z` in the chosen coset. -/
structure Good (A c z : 𝓞 K) : Prop where
  one_z : ∀ v ∈ P.Q0, OrdOne v z
  one_F : ∀ v ∈ P.Q0, OrdOne v (radicand A c z)
  unit_z : ∀ v ∈ P.all, v ∉ P.Q0 → z ∉ v.asIdeal
  unit_h : ∀ v ∈ P.all, cof A c z ∉ v.asIdeal
  split : ∀ v ∈ P.Sf, NearSq v (radicand A c z)
  split_out : ∀ v ∈ P.outer, v ∉ P.Q0 → NearSq v (radicand A c z)

variable {P}

theorem Good.near {A c z : 𝓞 K} (g : P.Good A c z) {v : Pl K} (hv : v ∈ P.Qv) :
    NearSq v (radicand A c z) :=
  g.split_out v (P.mem_outer.2 ⟨P.Qv_all hv, P.Qv_not_Sf hv⟩) (P.Qv_not_Q0 hv)

theorem cof_sub {A c z : 𝓞 K} {v : Pl K} (hc : c ∈ v.asIdeal ^ depth v) :
    cof A c z - A ∈ v.asIdeal ^ depth v := by
  rw [cof, add_sub_cancel_left, sq]
  exact mul_mem_right _ _ (mul_mem_right _ _ hc)

theorem radicand_sub {A c z : 𝓞 K} {v : Pl K} (hc : c ∈ v.asIdeal ^ depth v) :
    radicand A c z - z * A ∈ v.asIdeal ^ depth v := by
  rw [radicand, ← mul_sub]; exact mul_mem_left _ _ (cof_sub hc)

/-- The local condition on `z` at `v`. -/
def Local (P : Pls K) (A : 𝓞 K) (v : Pl K) (z : 𝓞 K) : Prop :=
  if v ∈ P.Sf then z ∉ v.asIdeal
  else if v ∈ P.Q0 then OrdOne v z
  else z * A - 1 ∈ v.asIdeal ^ depth v

theorem exists_local {A c : 𝓞 K} (hp : P.Pair A c) (v : Pl K) : ∃ z, P.Local A v z := by
  unfold Local
  split_ifs with h1 h2
  · exact ⟨1, one_notMem v⟩
  · obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    exact ⟨π, ordOne_of_val hπ⟩
  · obtain ⟨b, hb⟩ := exists_inv_mod (fun h => h1 (hp.A_supp v h)) (depth v)
    exact ⟨b, hb⟩

theorem Local.of_cong {A : 𝓞 K} {v : Pl K} {z z' : 𝓞 K} (h : P.Local A v z)
    (hc : z' - z ∈ v.asIdeal ^ depth v) : P.Local A v z' := by
  unfold Local at *
  split_ifs at * with h1 h2
  · exact notMem_of_sub_mem h (mem_of_mem_depth hc)
  · exact h.of_sub_mem (pow_le_pow_right (Nat.le_add_left 2 _) hc)
  · rw [show z' * A - 1 = (z' - z) * A + (z * A - 1) by ring]
    exact add_mem (mul_mem_right _ _ hc) h

theorem good_of_local {A c z : 𝓞 K} (hp : P.Pair A c)
    (hl : ∀ v ∈ P.all, P.Local A v z) : P.Good A c z := by
  have hS : ∀ v ∈ P.Sf, z ∉ v.asIdeal := fun v hv => by
    simpa [Local, hv] using hl v (P.Sf_all hv)
  have hQ : ∀ v ∈ P.Q0, OrdOne v z := fun v hv => by
    obtain ⟨h1, h2⟩ := P.Q0_sub v hv
    simpa [Local, hv, h2] using hl v (P.mem_all.2 (Or.inl h1))
  have hO : ∀ v ∈ P.outer, v ∉ P.Q0 →
      radicand A c z - 1 ∈ v.asIdeal ^ depth v := fun v hv hq => by
    obtain ⟨h1, h2⟩ := P.mem_outer.1 hv
    have := hl v h1
    simp only [Local, h2, hq, ite_false] at this
    simpa using add_mem (radicand_sub (A := A) (z := z) (hp.c_in v hv)) this
  have hU : ∀ v ∈ P.outer, v ∉ P.Q0 → radicand A c z ∉ v.asIdeal := fun v hv hq =>
    notMem_of_sub_mem (one_notMem v) (mem_of_mem_depth (hO v hv hq))
  have hh : ∀ v ∈ P.all, cof A c z ∉ v.asIdeal := fun v hv => by
    by_cases hs : v ∈ P.Sf
    · refine notMem_of_sub_mem (mul_notMem (pow_notMem (hp.c_out v hs) 2) (hS v hs)) ?_
      rw [cof, add_sub_cancel_right]; exact mem_of_mem_depth (hp.A_deep v hs)
    · exact notMem_of_sub_mem (fun h => hs (hp.A_supp v h))
        (mem_of_mem_depth (cof_sub (hp.c_in v (P.mem_outer.2 ⟨hv, hs⟩))))
  have hQa : ∀ v ∈ P.Q0, v ∈ P.all := fun v hv => P.mem_all.2 (Or.inl (P.Q0_sub v hv).1)
  refine ⟨hQ, fun v hv => (hQ v hv).mul (hh v (hQa v hv)), fun v hv hq => ?_, hh,
    fun v hv => ?_, fun v hv hq => ?_⟩
  · by_cases hs : v ∈ P.Sf
    · exact hS v hs
    · exact fun h => hU v (P.mem_outer.2 ⟨hv, hs⟩) hq (mul_mem_right _ _ h)
  · refine ⟨c * z, mul_notMem (hp.c_out v hv) (hS v hv), ?_⟩
    rw [show radicand A c z - (c * z) ^ 2 = z * A by rw [radicand, cof]; ring]
    exact mul_mem_left _ _ (hp.A_deep v hv)
  · exact ⟨1, one_notMem v, by simpa using hO v hv hq⟩

/-- **Choice of `z₀`.** Every element of the coset `z₀ + M` satisfies the local conditions. -/
theorem Pair.exists_coset {A c : 𝓞 K} (hp : P.Pair A c) :
    ∃ z₀ : 𝓞 K, ∀ z, z - z₀ ∈ P.M → P.Good A c z := by
  choose x hx using exists_local hp
  obtain ⟨z₀, hz₀⟩ := exists_crt P.all depth x
  exact ⟨z₀, fun z hz => good_of_local hp fun v hv =>
    ((hx v).of_cong (hz₀ v hv)).of_cong (mem_ppow.1 hz v hv)⟩

/-! ### Factorization outside `T₀` -/

/-- `I` has no prime factor in `T₀`. -/
def Outside (P : Pls K) (I : Ideal (𝓞 K)) : Prop := ∀ v ∈ P.T0, ¬ I ≤ v.asIdeal

theorem outside_of_span {x : 𝓞 K} (h : ∀ v ∈ P.T0, x ∉ v.asIdeal) :
    P.Outside (span {x}) := fun v hv hle => h v hv (hle (mem_span_singleton_self x))

theorem Outside.mul {I J : Ideal (𝓞 K)} (hI : P.Outside I) (hJ : P.Outside J) :
    P.Outside (I * J) := fun v hv h => (v.isPrime.mul_le.1 h).elim (hI v hv) (hJ v hv)

theorem q0_dvd_of {x : 𝓞 K} (h : ∀ v ∈ P.Q0, x ∈ v.asIdeal) : P.q0 ∣ span {x} :=
  dvd_span_singleton.2 (mem_ppow.2 fun v hv => by simpa using h v hv)

/-- If `x` has order one on `Q0` and zero on the rest of `T₀`, then `(x) = q₀ [x]`. -/
theorem exists_outside {x : 𝓞 K} (h1 : ∀ v ∈ P.Q0, OrdOne v x)
    (h0 : ∀ v ∈ P.T0, v ∉ P.Q0 → x ∉ v.asIdeal) :
    ∃ J, span {x} = P.q0 * J ∧ P.Outside J := by
  obtain ⟨J, hJ⟩ := q0_dvd_of fun v hv => (h1 v hv).1
  refine ⟨J, hJ, fun v hv hle => ?_⟩
  by_cases hq : v ∈ P.Q0
  · refine (h1 v hq).2 (dvd_span_singleton.1 ?_)
    rw [hJ, sq]
    exact mul_dvd_mul (dvd_iff_le.2 (P.q0_le_iff.2 hq))
      (dvd_iff_le.2 hle)
  · exact h0 v hv hq (dvd_span_singleton.1 (hJ ▸ dvd_mul_of_dvd_right (dvd_iff_le.2 hle) _))

theorem factor_unique {x : 𝓞 K} {I J J' : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (h : span {x} = I * J) (h' : span {x} = I * J') : J = J' :=
  mul_left_cancel₀ hI (h.symm.trans h')

theorem Good.factor_z {A c z : 𝓞 K} (g : P.Good A c z) :
    ∃ J, span {z} = P.q0 * J ∧ P.Outside J :=
  exists_outside g.one_z fun v hv => g.unit_z v (P.mem_all.2 (Or.inl hv))

theorem Good.outside_h {A c z : 𝓞 K} (g : P.Good A c z) : P.Outside (span {cof A c z}) :=
  outside_of_span fun v hv => g.unit_h v (P.mem_all.2 (Or.inl hv))

/-- `(F)` is squarefree when its part outside `T₀` is. -/
theorem Good.sqFree {A c z : 𝓞 K} (g : P.Good A c z)
    (h : ∀ v : Pl K, v ∉ P.T0 → radicand A c z ∉ v.asIdeal ^ 2) :
    SqFree (radicand A c z) := by
  intro v hv
  by_cases ht : v ∈ P.T0
  · by_cases hq : v ∈ P.Q0
    · exact (g.one_F v hq).2 hv
    · have ha := P.mem_all.2 (Or.inl ht)
      exact mul_notMem (g.unit_z v ha hq) (g.unit_h v ha) (pow_le_self two_ne_zero hv)
  · exact h v ht hv

/-- The same from a squarefree cofactor. -/
theorem Good.sqFree_of_factor {A c z : 𝓞 K} (g : P.Good A c z) {J : Ideal (𝓞 K)}
    (hJ : span {radicand A c z} = P.q0 * J) (hs : Squarefree J) :
    SqFree (radicand A c z) := by
  refine g.sqFree fun v hv h => ?_
  rw [← dvd_span_singleton, hJ, sq] at h
  have hnd : ¬ v.asIdeal ∣ P.q0 := fun hd => hv (P.Q0_sub v (P.q0_le_iff.1 (le_of_dvd hd))).1
  have hc : IsCoprime v.asIdeal P.q0 := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hnd (dvd_iff_le.2 (sup_eq_left.1 (v.isMaximal.eq_of_le hne le_sup_left).symm))
  exact v.prime.not_isUnit (hs _ ((hc.mul_left hc).dvd_of_dvd_mul_left h))

theorem span_radicand (A c z : 𝓞 K) :
    span {radicand A c z} = span {z} * span {cof A c z} :=
  (span_singleton_mul_span_singleton _ _).symm

/-- `F` is not a square in `K` once some prime divides it to order exactly one. -/
theorem not_isSquare_of_ordOne {v : Pl K} {F : 𝓞 K} (h : OrdOne v F) : ¬ IsSquare (F : K) :=
  fun hs => h.not_locSq (LocSq.isSquare hs)

/-- A nonunit generating a squarefree ideal is not a square. -/
theorem not_isSquare_of_sqFree {F : 𝓞 K} (h : SqFree F) (hu : ¬ IsUnit F) :
    ¬ IsSquare (F : K) := by
  obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
    (RingOfIntegers.not_isField K) (span {F})).1 (mt span_singleton_eq_top.1 hu)
  exact not_isSquare_of_ordOne (v := v) ⟨hv (mem_span_singleton_self F), h v⟩

end Pls

end QuaternionKernel.Mass
