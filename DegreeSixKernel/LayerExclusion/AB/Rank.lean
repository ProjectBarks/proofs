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
public import DegreeSixKernel.LayerExclusion.AB.BC
public import DegreeSixKernel.LayerExclusion.L.Frame
public import DegreeSixKernel.LayerExclusion.Mod.Units
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lemma 23 over the finite group `(ℤ/p^N)^8`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.AB

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L Module Finset
open LayerExclusion.Mod (redv)
open scoped TensorProduct

variable {v : Place} {N : ℕ}

/-- The finite unipotent group `(ℤ/p^N)^8`. -/
abbrev UV (v : Place) (N : ℕ) : Type := Ps → ZMod (v.prime ^ N)

/-- The pairing. -/
def dotH (ξ : UV v N) : UV v N →+ ZMod (v.prime ^ N) :=
  AddMonoidHom.mk' (fun x => ∑ p, ξ p * x p) fun x y => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]

theorem dotH_apply (ξ x : UV v N) : dotH ξ x = ∑ p, ξ p * x p := rfl

theorem dotH_single (ξ : UV v N) (p : Ps) (a : ZMod (v.prime ^ N)) :
    dotH ξ (Pi.single p a) = ξ p * a := by
  rw [dotH_apply, sum_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, mul_zero])
    (by simp), Pi.single_eq_same]

/-- The entries of a model point. -/
def xv (x : Xi v N) : UV v N := fun p => xat x p

theorem xv_mul (x y : Xi v N) (p : Ps) : xv (x * y) p = xv x p * xv y p := rfl

theorem xv_inj : Function.Injective (xv (v := v) (N := N)) := fun _ _ h =>
  xat_ext fun p => Units.ext (congrFun h p)

/-- Scaling by a model point. -/
def mulH (d : Xi v N) : UV v N →+ UV v N :=
  AddMonoidHom.mk' (fun x p => xv d p * x p) fun x y => funext fun p => mul_add _ _ _

theorem mulH_apply (d : Xi v N) (x : UV v N) (p : Ps) : mulH d x p = xv d p * x p := rfl

/-- The swap. -/
def swH (κ : Xi v N) : UV v N →+ UV v N :=
  AddMonoidHom.mk' (fun x p => xv κ p * x (swP p)) fun x y => funext fun p => mul_add _ _ _

theorem swH_apply (κ : Xi v N) (x : UV v N) (p : Ps) : swH κ x p = xv κ p * x (swP p) := rfl

/-- Adding `l` times column `i` to column `j`. -/
def colS {R : Type*} [CommRing R] (i j : Cl) (l : R) (x : Ps → R) : Ps → R :=
  x + fun p => if p.2 = j then x (p.1, i) * l else 0

/-- Adding `l` times row `!a` to row `a`. -/
def rowS {R : Type*} [CommRing R] (a : Bool) (l : R) (x : Ps → R) : Ps → R :=
  x + fun p => if p.1 = a then x (!a, p.2) * l else 0

theorem colS_add {R : Type*} [CommRing R] (i j : Cl) (l : R) (x y : Ps → R) :
    colS i j l (x + y) = colS i j l x + colS i j l y := by
  funext p; simp only [colS, Pi.add_apply]; split_ifs <;> ring

theorem rowS_add {R : Type*} [CommRing R] (a : Bool) (l : R) (x y : Ps → R) :
    rowS a l (x + y) = rowS a l x + rowS a l y := by
  funext p; simp only [rowS, Pi.add_apply]; split_ifs <;> ring

def colH (i j : Cl) (l : ZMod (v.prime ^ N)) : UV v N →+ UV v N :=
  AddMonoidHom.mk' (colS i j l) (colS_add i j l)

def rowH (a : Bool) (l : ZMod (v.prime ^ N)) : UV v N →+ UV v N :=
  AddMonoidHom.mk' (rowS a l) (rowS_add a l)

theorem dot_colS (i j : Cl) (l : ZMod (v.prime ^ N)) (ξ x : UV v N) :
    dotH ξ (colS i j l x) = dotH (colS j i l ξ) x := by
  simp only [dotH_apply, colS, Pi.add_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  obtain ⟨_ | _, _ | _⟩ := i <;> obtain ⟨_ | _, _ | _⟩ := j <;> simp <;> ring

theorem dot_rowS (a : Bool) (l : ZMod (v.prime ^ N)) (ξ x : UV v N) :
    dotH ξ (rowS a l x) = dotH (rowS (!a) l ξ) x := by
  simp only [dotH_apply, rowS, Pi.add_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> simp <;> ring

theorem dot_mulH (d : Xi v N) (ξ x : UV v N) : dotH ξ (mulH d x) = dotH (mulH d ξ) x :=
  by
  rw [dotH_apply, dotH_apply]
  exact sum_congr rfl fun p _ => by simp only [mulH_apply]; ring

theorem dot_swH (κ : Xi v N) (hκ : ∀ p, xv κ p * xv κ (swP p) = 1) (x : Xi v N) (y : UV v N) :
    dotH (xv x⁻¹) (swH κ y) = dotH (xv (swp κ x)⁻¹) y := by
  have key : ∀ p, xv (swp κ x)⁻¹ p = xv x⁻¹ (swP p) * xv κ (swP p) := fun p => by
    have h1 : xv (swp κ x) p * xv (swp κ x)⁻¹ p = 1 := by
      rw [← xv_mul, mul_inv_cancel]; rfl
    have h2 : xv x (swP p) * xv x⁻¹ (swP p) = 1 := by
      rw [← xv_mul, mul_inv_cancel]; rfl
    change xv κ p * xv x (swP p) * _ = 1 at h1
    linear_combination (xv x⁻¹ (swP p) * xv κ (swP p)) * h1 - xv (swp κ x)⁻¹ p * hκ p -
      xv (swp κ x)⁻¹ p * (xv κ p * xv κ (swP p)) * h2
  simp only [dotH_apply, key, swH_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, swP, Bool.not_true, Bool.not_false]
  ring

/-- **Lemma 20(a)** by elementary shears. -/
theorem exists_units (hv : 5 ≤ v.prime) (hN : 1 ≤ N) (P : UV v N → Prop)
    (hcol : ∀ i j, i ≠ j → ∀ l ξ, P ξ → P (colS i j l ξ))
    (hrow : ∀ a l ξ, P ξ → P (rowS a l ξ)) {ξ : UV v N} (hξ : P ξ) {q : Ps}
    (hq : IsUnit (ξ q)) : ∃ ξ', P ξ' ∧ ∀ p, IsUnit (ξ' p) := by
  obtain ⟨a, i⟩ := q
  obtain ⟨l, hl, -⟩ := LayerExclusion.Mod.exists_shift hv hN (a := ξ (!a, i)) (c := ξ (!a, i)) hq hq
  have h1 := hrow (!a) l ξ hξ
  set η := rowS (!a) l ξ with hη
  have hu : ∀ b, IsUnit (η (b, i)) := fun b => by
    by_cases hb : b = !a
    · subst hb; simpa [hη, rowS, mul_comm] using hl
    · obtain rfl : b = a := by revert hb; cases a <;> cases b <;> simp
      simpa [hη, rowS] using hq
  have step : ∀ S : Finset Cl, ∃ ζ, P ζ ∧ (∀ b, IsUnit (ζ (b, i))) ∧
      ∀ j ∈ S, ∀ b, IsUnit (ζ (b, j)) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨η, h1, hu, by simp⟩
    | insert j S _ ih =>
      obtain ⟨ζ, hζ, hi, hS⟩ := ih
      by_cases hj : i = j
      · subst hj
        refine ⟨ζ, hζ, hi, fun k hk => ?_⟩
        rcases mem_insert.1 hk with rfl | hk
        exacts [hi, hS k hk]
      obtain ⟨m, hm, hm'⟩ := LayerExclusion.Mod.exists_shift hv hN (a := ζ (false, j))
        (c := ζ (true, j)) (hi false) (hi true)
      have hne : ∀ b k, k ≠ j → colS i j m ζ (b, k) = ζ (b, k) := fun b k hk => by
        simp [colS, hk]
      refine ⟨_, hcol i j hj m ζ hζ, fun b => by rw [hne b i hj]; exact hi b, fun k hk b => ?_⟩
      by_cases hk' : k = j
      · subst hk'
        cases b
        · simpa [colS, mul_comm] using hm
        · simpa [colS, mul_comm] using hm'
      · rw [hne b k hk']; exact hS k ((mem_insert.1 hk).resolve_left hk') b
  obtain ⟨ζ, hζ, -, h⟩ := step univ
  exact ⟨ζ, hζ, fun p => h p.2 (mem_univ _) p.1⟩

/-! ## Characters -/

section Chars
variable {L : Type*} [Field L] (ω : AddChar (ZMod (v.prime ^ N)) L)

/-- The character indexed by `ξ`. -/
def chv (ξ : UV v N) : AddChar (UV v N) L := ω.compAddMonoidHom (dotH ξ)

theorem chv_apply (ξ x : UV v N) : chv ω ξ x = ω (dotH ξ x) := rfl

theorem chv_comp {ξ ξ' : UV v N} {β : UV v N →+ UV v N} (h : ∀ x, dotH ξ (β x) = dotH ξ' x) :
    (chv ω ξ).compAddMonoidHom β = chv ω ξ' := AddChar.ext _ _ fun x => congrArg ω (h x)

variable {ω}

/-- An injective character of `ℤ/p^N` onto the `p^N`-th roots of unity. -/
structure GoodOm (ω : AddChar (ZMod (v.prime ^ N)) L) : Prop where
  inj : Function.Injective ω
  surj : ∀ μ : L, μ ^ v.prime ^ N = 1 → ∃ a, ω a = μ

theorem exists_om [IsAlgClosed L] (hp : (v.prime : L) ≠ 0) :
    ∃ ω : AddChar (ZMod (v.prime ^ N)) L, GoodOm ω := by
  have : NeZero ((v.prime ^ N : ℕ) : L) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hp⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (v.prime ^ N)
  refine ⟨AddChar.zmodChar _ hζ.pow_eq_one, fun a b h => ?_, fun μ hμ => ?_⟩
  · exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
  · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨i, (AddChar.zmodChar_apply' _ i).trans hi⟩

theorem GoodOm.chv_inj (hω : GoodOm ω) : Function.Injective (chv ω) := fun ξ ξ' h =>
  funext fun p => hω.inj (by
    have := DFunLike.congr_fun h (Pi.single p 1)
    rwa [chv_apply, chv_apply, dotH_single, dotH_single, mul_one, mul_one] at this)

theorem GoodOm.exists_chv (hω : GoodOm ω) (χ : AddChar (UV v N) L) : ∃ ξ, chv ω ξ = χ := by
  choose ξ hξ using fun p : Ps => hω.surj (χ (Pi.single p 1)) (by
    rw [← AddChar.map_nsmul_eq_pow, ← Pi.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      Pi.single_zero, AddChar.map_zero_eq_one])
  refine ⟨ξ, AddChar.ext _ _ fun x => ?_⟩
  rw [← univ_sum_single x]
  refine Finset.sum_induction _ (fun y => chv ω ξ y = χ y)
    (fun a b ha hb => by rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ha, hb])
    (by rw [AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]) fun p _ => ?_
  have : (Pi.single p (x p) : UV v N) = (x p).val • (Pi.single p 1 : UV v N) := by
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [this, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, chv_apply, dotH_single, mul_one,
    hξ]

end Chars

/-- Multiplication by `p^(N-1)`. -/
def deepH (v : Place) (N : ℕ) : UV v N →+ UV v N :=
  AddMonoidHom.mk' (fun x => (v.prime ^ (N - 1)) • x) fun x y => smul_add _ _ _

theorem isUnit_of_deep (hN : 1 ≤ N) {a : ZMod (v.prime ^ N)}
    (h : a * ((v.prime ^ (N - 1) : ℕ) : ZMod (v.prime ^ N)) ≠ 0) : IsUnit a := by
  refine LayerExclusion.Mod.isUnit_of_redv hN fun h0 => h ?_
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ']
  exact mul_dvd_mul_right h0 _

theorem exists_isUnit_of_deep {L : Type*} [Field L] {ω : AddChar (ZMod (v.prime ^ N)) L}
    (hN : 1 ≤ N) {ξ x : UV v N} (hx : x ∈ (deepH v N).range) (h : chv ω ξ x ≠ 1) :
    ∃ p, IsUnit (ξ p) := by
  by_contra hc
  push Not at hc
  obtain ⟨y, rfl⟩ := hx
  apply h
  rw [chv_apply, dotH_apply, sum_eq_zero, AddChar.map_zero_eq_one]
  intro p _
  have : ξ p * ((v.prime ^ (N - 1) : ℕ) : ZMod (v.prime ^ N)) = 0 :=
    not_not.1 fun h => hc p (isUnit_of_deep hN h)
  change ξ p * ((v.prime ^ (N - 1)) • y p) = 0
  rw [nsmul_eq_mul, ← mul_assoc, this, zero_mul]

/-! ## The rank bound -/

section Rank
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Some injective operator twists by `β`. -/
def Moves (ρ : URep F V (UV v N)) (β : UV v N →+ UV v N) : Prop :=
  ∃ S : End F V, ρ.Twists S β ∧ Function.Injective S

/-- The available moves. -/
structure HasMoves (ρ : URep F V (UV v N)) : Prop where
  tor : ∀ d : Tor v, Moves ρ (mulH (Tor.rr N d)⁻¹)
  col : ∀ i j, i ≠ j → ∀ l, Moves ρ (colH i j l)
  row : ∀ a l, Moves ρ (rowH a l)

theorem exists_tor_rr (hN : 1 ≤ N) (d : Fin 3 → RU v N) (z : RU v N) :
    ∃ t : Tor v, Tor.rr N t = scl (z ^ 3) * tor d :=
  ⟨Tor.ofZ (lu hN z) * Tor.ofT fun i => lu hN (d i), by simp [Tor.rr_ofZ, Tor.rr_ofT]⟩

theorem dot_mulH_inv (d x : Xi v N) (y : UV v N) :
    dotH (xv x⁻¹) (mulH d⁻¹ y) = dotH (xv (d * x)⁻¹) y := by
  rw [dot_mulH, mul_inv]; rfl

theorem Moves.eig_ne_bot {L : Type*} [Field L] [_root_.Algebra F L] {ρ : URep F V (UV v N)}
    {β : UV v N →+ UV v N} (h : Moves ρ β) {ω : AddChar (ZMod (v.prime ^ N)) L} {ξ ξ' : UV v N}
    (hβ : ∀ x, dotH ξ (β x) = dotH ξ' x) (hξ : (ρ.bc L).eig (chv ω ξ) ≠ ⊥) :
    (ρ.bc L).eig (chv ω ξ') ≠ ⊥ := by
  obtain ⟨S, hS, hinj⟩ := h
  have hinjL : Function.Injective (S.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) S hinj
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hξ
  have := (hS.bc L).mem_eig hw
  rw [chv_comp ω hβ] at this
  exact (Submodule.ne_bot_iff _).2 ⟨_, this, fun h => hw0 (hinjL (h.trans (map_zero _).symm))⟩

theorem twists_mem {L : Type*} [Field L] [_root_.Algebra F L] {ρ : URep F V (UV v N)}
    {S : End F V} {β : UV v N →+ UV v N} (hS : ρ.Twists S β)
    {ω : AddChar (ZMod (v.prime ^ N)) L} {ξ ξ' : UV v N}
    (hβ : ∀ x, dotH ξ (β x) = dotH ξ' x) {w : L ⊗[F] V} (hw : w ∈ (ρ.bc L).eig (chv ω ξ)) :
    S.baseChange L w ∈ (ρ.bc L).eig (chv ω ξ') := by
  have := (hS.bc L).mem_eig hw
  rwa [chv_comp ω hβ] at this

/-- **Lemma 23, abstract form.** -/
theorem le_rk2 [FiniteDimensional F V] (hp : (v.prime : F) ≠ 0) (hv : 5 ≤ v.prime)
    (hN : 1 ≤ N) (ρ : URep F V (UV v N)) (hM : HasMoves ρ)
    (hmove : ∃ x ∈ (deepH v N).range, ρ.op x ≠ 1)
    {t s c : End F V} {a b κ : Xi v N} (hκ : ∀ p, xv κ p * xv κ (swP p) = 1)
    (ht : ρ.Twists t (mulH a⁻¹)) (hs : ρ.Twists s (mulH b⁻¹)) (hc : ρ.Twists c (swH κ))
    (hfix : t ^ orderOf a = 1)
    (hσ : ∀ x y, cyc a x = cyc a y → cyc a (swp κ x) = cyc a (swp κ y))
    {K : ℕ} (hfam : ∀ x : Xi v N, ∃ (d : Fin 3 → RU v N) (T : Finset (Xi v N)), K ≤ T.card ∧
      IsQuadFamily a b (swp κ) T ∧ ∀ y ∈ T, ∃ z : RU v N, y = scl (z ^ 3) * (tor d * x)) :
    K ≤ rk2 t s c := by
  classical
  let L := AlgebraicClosure F
  let ρL := ρ.bc L
  let D := (deepH v N).range
  have hD : (Fintype.card D : F) ≠ 0 := by
    have hdvd : Fintype.card D ∣ v.prime ^ (N * Nat.card Ps) := by
      rw [← Nat.card_eq_fintype_card]
      refine (AddSubgroup.card_addSubgroup_dvd_card D).trans ?_
      rw [Nat.card_fun, Nat.card_zmod, ← pow_mul]
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (prime_prime v)).1 hdvd
    rw [hk, Nat.cast_pow]; exact pow_ne_zero _ hp
  have hDL : (Fintype.card D : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]; exact (_root_.map_ne_zero _).mpr hD
  have hpL : (v.prime : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]; exact (_root_.map_ne_zero _).mpr hp
  have hne : ρL.avg D ≠ (Fintype.card D : L) • 1 := fun h => by
    obtain ⟨x, hx, hx1⟩ := hmove
    apply hx1
    have := ρL.op_avg D hx
    rw [h, mul_smul_comm, mul_one] at this
    have h2 : (ρ.op x).baseChange L = (1 : End F V).baseChange L :=
      (smul_right_injective _ hDL this).trans (LinearMap.baseChange_one F V).symm
    ext w
    have h3 := congr($h2 ((1 : L) ⊗ₜ[F] w))
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := L) V h3
  obtain ⟨χ, ⟨x, hx, hx1⟩, hχ0⟩ := ρL.exists_eig D hDL hne
  obtain ⟨ω, hω⟩ := exists_om (N := N) hpL
  obtain ⟨ξ, rfl⟩ := hω.exists_chv χ
  obtain ⟨q, hq⟩ := exists_isUnit_of_deep hN hx hx1
  obtain ⟨η, hη, hu⟩ := exists_units hv hN (fun ξ => ρL.eig (chv ω ξ) ≠ ⊥)
    (fun i j hij l ξ => (hM.col j i hij.symm l).eig_ne_bot (dot_colS j i l ξ))
    (fun a l ξ => (hM.row (!a) l).eig_ne_bot fun y => by
      have := dot_rowS (!a) l ξ y
      rwa [Bool.not_not] at this) hχ0 hq
  let x₀ : Xi v N := fun a p b => (hu (a, p, b)).unit⁻¹
  have hx₀ : xv x₀⁻¹ = η := funext fun p => by
    change ((hu p).unit⁻¹⁻¹ : RU v N).1 = _
    rw [inv_inv]; rfl
  rw [← hx₀] at hη
  obtain ⟨d, T, hK, hT, hmem⟩ := hfam x₀
  refine hK.trans (le_trans ?_ (rk2_baseChange_le (L := L) t s c))
  refine le_rank_quad' (Z := fun x => ρL.eig (chv ω (xv x⁻¹)))
    (ρL.iSupIndep_eig.comp (hω.chv_inj.comp (xv_inj.comp inv_injective))) (fun y hy => ?_) hT hσ
    (fun x w hw => twists_mem ht (dot_mulH_inv a x) hw)
    (fun x w hw => twists_mem hs (dot_mulH_inv b x) hw)
    (fun x w hw => twists_mem hc (dot_swH κ hκ x) hw) fun x w _ => ?_
  · obtain ⟨z, rfl⟩ := hmem y hy
    obtain ⟨e, he⟩ := exists_tor_rr hN d z
    have := (hM.tor e).eig_ne_bot (dot_mulH_inv _ x₀) hη
    rwa [he, mul_assoc] at this
  · rw [← LinearMap.baseChange_pow, hfix, LinearMap.baseChange_one]; rfl

end Rank

/-- The swap is an involution. -/
theorem kapR_mul_swP {Z : Setup} {M : MatModel Z v} {I : Invol Z} {t ε : Z.Gamma}
    (G : GPair (M := M) I t ε) (p : Ps) : xv (kapR N G.κ) p * xv (kapR N G.κ) (swP p) = 1 := by
  have hcc : ∀ g, G.c (G.c g) = g := fun g => by
    obtain ⟨g, rfl⟩ := G.F.e.surjective g
    rw [G.c_e, G.c_e, Inv.cV_cV]
  have h := hcc (un fun _ => 1)
  rw [G.c_un, G.c_un] at h
  have h2 : swV G.κ (swV G.κ fun _ => 1) p = 1 := by
    have := congrArg (fun g => mat g (.inl p.1) (.inr p.2)) h
    simpa [mat_un] using this
  simp only [swV, swP_swP, mul_one] at h2
  have h3 : kap G.κ p * kap G.κ (swP p) = 1 := uval_inj (by rw [map_mul, h2, map_one])
  have h4 : ∀ q, xat (kapR N G.κ) q = ru N (kap G.κ q) := fun q => by
    rw [kap, map_mul, map_inv]; rfl
  rw [xv, xv, h4, h4, ← Units.val_mul, ← map_mul, h3, map_one, Units.val_one]

end

end LayerExclusion.AB
end
