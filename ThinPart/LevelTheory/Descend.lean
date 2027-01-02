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

public import ThinPart.LevelTheory.Clifford

@[expose] public section

set_option linter.all false

/-!
# Characters of quotients and abelian normal subgroups given as subgroups
-/

namespace LevelTheory

open Finset TauCeti

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

theorem chi_mul_of_eq_deg {i : Irr G} {h : G} (hh : chi i h = deg i) (g : G) :
    chi i (g * h) = chi i g := by
  rw [chi_eq_deg_iff] at hh
  rw [← character_rep]
  simp [Representation.character, hh]

theorem TrivOn.mono {i : Irr G} {N M : Subgroup G} (h : TrivOn i N) (hle : M ≤ N) : TrivOn i M :=
  fun g hg => h g (hle hg)

theorem trivOn_bot (i : Irr G) : TrivOn i ⊥ := fun g hg => by rw [Subgroup.mem_bot.1 hg, chi_one]

theorem trivOn_triv (N : Subgroup G) : TrivOn (triv G) N := fun g _ => by simp

section Quot

variable (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]

omit [N.Normal] in
theorem sum_comp_mk (f : G ⧸ N → ℂ) : ∑ g : G, f g = Nat.card N * ∑ q, f q := by
  classical
  rw [← sum_fiberwise univ (fun g : G => (g : G ⧸ N)), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_congr rfl fun g hg => by rw [(mem_filter.1 hg).2], sum_const, nsmul_eq_mul]
  congr 2
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine card_nbij' (fun g => if h : g₀⁻¹ * g ∈ N then ⟨_, h⟩ else 1) (fun n => g₀ * n) ?_ ?_ ?_ ?_
  · simp
  · intro n _; simp
  · intro g hg
    have : g₀⁻¹ * g ∈ N := QuotientGroup.eq.1 (mem_filter.1 hg).2.symm
    simp [this]
  · intro n _; simp

theorem ip_comp_mk (f h : G ⧸ N → ℂ) : ip (fun g : G => f g) (fun g : G => h g) = ip f h := by
  unfold ip
  have := sum_comp_mk N fun q => f q * h q⁻¹
  simp only [QuotientGroup.mk_inv]
  rw [this, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  have : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  push_cast
  field_simp

/-- A character trivial on `N` descends to `G ⧸ N`. -/
theorem exists_descend {i : Irr G} (hi : TrivOn i N) :
    ∃ i' : Irr (G ⧸ N), ∀ g : G, chi i' g = chi i g := by
  let ρ : Representation ℂ (G ⧸ N) (Fin (deg i) → ℂ) :=
    QuotientGroup.lift N (rep i) fun g hg => (chi_eq_deg_iff i g).1 (hi g hg)
  have hρ : ∀ g : G, ρ.character g = chi i g := fun g => by rw [← character_rep]; rfl
  obtain ⟨m, hm⟩ := exists_expand_char ρ
  have hv : ρ.character ∈ virtualCharacters ℂ (G ⧸ N) := by
    rw [show ρ.character = ∑ j, (m j) • chi j from funext fun q => by simp [hm]]
    exact sum_mem fun j _ => nsmul_mem (chi_mem_virtual j) _
  have hn : ip ρ.character ρ.character = 1 := by
    rw [← ip_comp_mk]; simp only [hρ, ip_chi, ite_true]
  obtain ⟨i', hi'⟩ := exists_chi_eq_of_virtual hv hn (n := deg i)
    (by rw [← QuotientGroup.mk_one, hρ, chi_one])
  exact ⟨i', fun g => by rw [hi', hρ]⟩

/-- Inflation of characters along `G → G ⧸ N`. -/
theorem exists_inflate (i' : Irr (G ⧸ N)) : ∃ i : Irr G, ∀ g : G, chi i g = chi i' g := by
  obtain ⟨i, hi⟩ := exists_chi_eq_of_virtual (G := G) (f := fun g : G => chi i' g)
    (comp_mem_virtualCharacters (QuotientGroup.mk' N) (chi_mem_virtual i'))
    (by rw [ip_comp_mk, ip_chi, ite_eq_left rfl]) (n := deg i') (by simp)
  exact ⟨i, fun g => by rw [hi]⟩

end Quot

/-- At most `[G : N]` irreducible characters are trivial on the normal subgroup `N`. -/
theorem card_trivOn_le (N : Subgroup G) [N.Normal] (s : Finset (Irr G))
    (hs : ∀ i ∈ s, TrivOn i N) : s.card ≤ N.index := by
  have := Fintype.ofFinite (G ⧸ N)
  choose f hf using fun i : s => exists_descend N (hs i i.2)
  have hinj : Function.Injective f := fun i j h => Subtype.ext <| chi_injective <| funext fun g => by
    rw [← hf, ← hf, h]
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Irr (G ⧸ N)) := Fintype.card_le_of_injective f hinj
    _ ≤ ∑ i : Irr (G ⧸ N), deg i ^ 2 := by
        simpa using sum_le_sum fun i (_ : i ∈ univ) => Nat.one_le_pow 2 _ (deg_pos i)
    _ = N.index := sum_deg_sq

/-! ### Abelian normal subgroups given as subgroups -/

/-- An abelian normal subgroup as a commutative group. -/
def AbSub (H : Subgroup G) (_ : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : Type _ := H

variable {H : Subgroup G} (hc : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)

instance : CommGroup (AbSub H hc) :=
  { (inferInstance : Group H) with mul_comm := fun x y => Subtype.ext (hc _ x.2 _ y.2) }

instance : Finite (AbSub H hc) := inferInstanceAs (Finite H)

/-- The underlying element. -/
def AbSub.val (a : AbSub H hc) : G := (show H from a).1

def AbSub.mk (g : G) (hg : g ∈ H) : AbSub H hc := (⟨g, hg⟩ : H)

omit [Fintype G] in
theorem AbSub.ext {a b : AbSub H hc} (h : AbSub.val hc a = AbSub.val hc b) : a = b :=
  Subtype.ext h

/-- The `AbNormal` structure on an abelian normal subgroup. -/
def abNormalOf [H.Normal] : AbNormal G (AbSub H hc) where
  φ := H.subtype
  inj := Subtype.val_injective
  act := MulAut.conjNormal (H := H)
  compat _ _ := rfl

/-- If a nonnegative combination of characters takes its value at `1` also at `g`, every
constituent is trivial at `g`. -/
theorem chi_eq_deg_of_sum {m : Irr G → ℕ} {g : G}
    (h : ∑ i, (m i : ℂ) * chi i g = ∑ i, (m i : ℂ) * deg i) {i : Irr G} (hi : m i ≠ 0) :
    chi i g = deg i := by
  have hre : ∑ k, (m k : ℝ) * (deg k - (chi k g).re) = 0 := by
    have h' := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero] at h'
    simp only [mul_sub, sum_sub_distrib, h', sub_self]
  have hle : ∀ k, (chi k g).re ≤ deg k := fun k => (Complex.re_le_norm _).trans (norm_chi_le k g)
  have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (by positivity)
    (sub_nonneg.2 (hle k))).1 hre i (mem_univ i)
  have h1 : (chi i g).re = deg i := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by exact_mod_cast h) hi
    · linarith
  have h2 := Complex.normSq_eq_norm_sq (chi i g)
  rw [Complex.normSq_apply, h1] at h2
  have h3 : ‖chi i g‖ ^ 2 ≤ (deg i : ℝ) ^ 2 := by gcongr; exact norm_chi_le i g
  exact Complex.ext (by simpa using h1) (by simp; nlinarith)

theorem invDim_triv {H : Type*} [Group H] [Fintype H] (φ : H →* G) : invDim φ (triv G) = 1 := by
  have : (invDim φ (triv G) : ℂ) = 1 := by
    rw [invDim, ← ip_comp]
    have := ip_chi (triv H) (triv H)
    rw [ite_eq_left rfl] at this
    rw [← this]
    congr 1; funext h; simp
  exact_mod_cast this

/-- A proper subgroup containing a normal subgroup `N` has index larger than the degree of some
nontrivial character trivial on `N`. -/
theorem exists_deg_lt_index (N H : Subgroup G) [N.Normal] (hNH : N ≤ H) (hH : H ≠ ⊤) :
    ∃ i : Irr G, i ≠ triv G ∧ TrivOn i N ∧ deg i < H.index := by
  classical
  have := Fintype.ofFinite H
  have hφ : Function.Injective H.subtype := Subtype.val_injective
  have hsum : ∑ i : Irr G, invDim H.subtype i * deg i = H.index := by
    have := sum_mult_mul_deg hφ (triv H)
    rw [deg_triv, mul_one, ← H.card_mul_index, mul_comm (Nat.card H)] at this
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos this
  have hidx : 1 < H.index := Subgroup.one_lt_index_of_ne_top hH
  rw [← add_sum_erase _ _ (mem_univ (triv G))] at hsum
  simp only [invDim_triv, deg_triv, mul_one] at hsum
  obtain ⟨i, hi, hpos⟩ := exists_ne_zero_of_sum_ne_zero (s := univ.erase (triv G))
    (f := fun i => invDim H.subtype i * deg i) (by omega)
  have hm : invDim H.subtype i ≠ 0 := left_ne_zero_of_mul hpos
  refine ⟨i, ne_of_mem_erase hi, fun g hg => chi_eq_deg_of_sum (m := invDim H.subtype) ?_ hm, ?_⟩
  · simp only [invDim]
    rw [← induce_chi]
    simp only [← chi_one, ← induce_chi, induce, conjSum]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    have hmem : u * g * u⁻¹ ∈ H := hNH (Subgroup.Normal.conj_mem g hg u)
    rw [show chi (triv H) = fun _ => 1 from funext chi_triv]
    have e1 := ext0_apply hφ (fun _ => (1 : ℂ)) ⟨_, hmem⟩
    have e2 := ext0_apply hφ (fun _ => (1 : ℂ)) 1
    simp only [Subgroup.coe_subtype, OneMemClass.coe_one] at e1 e2
    simp [e1, e2]
  · have h1 : invDim H.subtype i * deg i ≤ ∑ i ∈ univ.erase (triv G), invDim H.subtype i * deg i :=
      single_le_sum (f := fun i => invDim H.subtype i * deg i) (fun _ _ => Nat.zero_le _) hi
    have h2 : deg i ≤ invDim H.subtype i * deg i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
    omega

end

end LevelTheory
