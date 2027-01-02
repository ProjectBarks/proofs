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

public import SuperApproximation.Extraction.Abstract
public import SuperApproximation.Affine.Openness
public import SuperApproximation.Extraction.Local

/-!
# The extraction system over a finite set of primes
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}

/-- Parameters of extraction over a finite set of primes. -/
structure XSys (G : Alg M) (κ : ℕ) where
  J : Finset ℕ
  hJ : Primes q₀ J
  L : ∀ (p : ℕ) [Fact p.Prime], p ∈ J → Loc G p κ
  l : ℕ → ℕ
  k : ℕ → ℕ
  m : ℕ → ℕ
  hl : ∀ p ∈ J, 4 * κ ≤ l p
  hk : ∀ p ∈ J, l p ≤ k p
  hk' : ∀ p ∈ J, 8 * κ ≤ k p
  hm : ∀ p ∈ J, 20 * k p ≤ m p
  hκ : 16 ≤ κ

namespace XSys
variable (X : XSys G κ)

/-- The modulus with exponents `e`. -/
def md (e : ℕ → ℕ) : ℕ := ∏ p ∈ X.J, p ^ e p

theorem md_mem (e : ℕ → ℕ) : X.md e ∈ moduli q₀ := Calculus.Ad.prod_mem_moduli _ _ X.hJ

theorem mem_md {e : ℕ → ℕ} {g : gen Ω} : g ∈ M.kH (X.md e) ↔ ∀ p ∈ X.J, g ∈ M.kH (p ^ e p) :=
  mem_prod_iff M.famH X.hJ

/-- The ambient group. -/
abbrev H : Subgroup (gen Ω) := M.kH (X.md X.l)

/-- The kernel. -/
abbrev K : Subgroup X.H := (M.kH (X.md X.m)).subgroupOf X.H

instance : X.K.Normal := (M.famH.normal _ (X.md_mem _)).subgroupOf _
instance : X.K.FiniteIndex := have := M.famH.fin _ (X.md_mem X.m); inferInstance
noncomputable instance : Fintype (X.H ⧸ X.K) := Fintype.ofFinite _

/-- The quotient map. -/
abbrev φ : X.H →* X.H ⧸ X.K := QuotientGroup.mk' X.K

abbrev I := X.J

instance (i : X.I) : Fact (i : ℕ).Prime := ⟨(X.hJ i i.2).1⟩

theorem hq (i : X.I) : ¬ (i : ℕ) ∣ q₀ := (X.hJ i i.2).2

theorem ar (i : X.I) : 16 ≤ κ ∧ 4 * κ ≤ X.l i ∧ X.l i ≤ X.k i ∧ 8 * κ ≤ X.k i ∧
    20 * X.k i ≤ X.m i ∧ extT (X.k i) = 19 * X.k i :=
  ⟨X.hκ, X.hl i i.2, X.hk i i.2, X.hk' i i.2, X.hm i i.2, rfl⟩

theorem kh_l (i : X.I) (g : X.H) : M.KH i (X.l i) g := X.mem_md.1 g.2 i i.2

theorem kh_m (i : X.I) {g : X.H} (hg : g ∈ X.φ.ker) : M.KH i (X.m i) g :=
  X.mem_md.1 (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff g).1 hg)) i i.2

/-- The weight of a prime. -/
def wt (i : X.I) : ℝ := X.k i * Real.log i

/-- The module at `i`. -/
abbrev N (i : X.I) {t : ℕ} (u : Fin t → X.H) : AddSubgroup (PVec i M.n) :=
  extN i (X.k i) fun j => (u j : gen Ω)

theorem stabN (i : X.I) {t : ℕ} (u : Fin t → X.H) : M.Stab i (divN (X.k i) (X.N i u)) :=
  (stab_genMod (M := M) (w := fun j => M.vP i (u j : gen Ω))
    (T := (extT (X.k i) + 1 : ℕ))).div _

theorem lat_m (i : X.I) {t : ℕ} (u : Fin t → X.H) : lat (X.m i) ≤ divN (X.k i) (X.N i u) :=
  (lat_anti (by have := X.ar i; omega)).trans lat_le_divN_extN

/-- The chart at `i`. -/
def chart (hO : ∀ i : X.I, ∀ x : PVec i M.𝔤.D, Dv (X.l i) x →
    ∃ g ∈ X.H, Dv (X.m i) (M.xP i g - x)) (i : X.I) : Chart (X.L i i.2) (X.l i) (X.m i) :=
  Chart.mk' _ X.H (X.hl i i.2) (by have := X.ar i; omega) (fun g hg => X.kh_l i ⟨g, hg⟩) (hO i)

/-- The exponent of the other factors. -/
def r (i : X.I) : ℕ := ∏ p ∈ X.J.erase i, p ^ X.m p

theorem r_coprime (i : X.I) : (X.r i).Coprime (i ^ X.m i) :=
  (Calculus.Ad.coprime_prod_primes (X.hJ i i.2).1 fun s hs =>
    ⟨(X.hJ s (mem_of_mem_erase hs)).1, ne_of_mem_erase hs⟩).pow_right _

theorem pow_r (i : X.I) {g : X.H} (hg : M.KH i (X.m i) g) : X.φ g ^ X.r i = 1 := by
  rw [← map_pow]
  refine (QuotientGroup.eq_one_iff _).2 ?_
  refine Subgroup.mem_subgroupOf.2 (X.mem_md.2 fun p hp => ?_)
  by_cases e : p = i
  · subst e; exact pow_mem hg _
  have := (X.hJ.mem hp).1
  obtain ⟨c, hc⟩ : p ^ X.m p ∣ X.r i := dvd_prod_of_mem (fun p => p ^ X.m p)
    (mem_erase.2 ⟨e, hp⟩)
  rw [Subgroup.coe_pow, hc, pow_mul]
  have hq := (X.hJ p hp).2
  have h1 := (X.L p hp).k16 (a := X.l p) (X.kh_l ⟨p, hp⟩ g) (by have := X.hl p hp; omega)
  exact pow_mem ((kh_ppow hq h1 (X.m p)).mono hq (Nat.le_add_right _ _)) c

/-- Extending a map on `H`. -/
def ext (u : X.H → X.H) (g : gen Ω) : gen Ω :=
  open Classical in if h : g ∈ X.H then (u ⟨g, h⟩ : gen Ω) else g

theorem ext_coe (u : X.H → X.H) (g : X.H) : X.ext u g = u g := by
  classical
  simp [ext]

/-- `g` brings progress at `i`. -/
def New (i : X.I) {t : ℕ} (u : Fin t → X.H) (g : X.H) : Prop :=
  M.vP i g ∉ divN (X.k i) (X.N i u)

def Act (i : X.I) {t : ℕ} (u : Fin t → X.H) : Prop := ¬ lat (extT (X.k i)) ≤ X.N i u

variable {X} in
/-- The dichotomy at one prime. -/
theorem dich (hO : ∀ i : X.I, ∀ x : PVec i M.𝔤.D, Dv (X.l i) x →
    ∃ g ∈ X.H, Dv (X.m i) (M.xP i g - x)) {sec : X.H ⧸ X.K → X.H}
    (hs : ∀ x, X.φ (sec x) = x) {t : ℕ} (u : Fin t → X.H) (i : X.I) (hA : X.Act i u) :
    open Classical in
    Fintype.card ((X.H ⧸ X.K) × (X.H ⧸ X.K)) ≤ 2000 * #{z | X.New i u (sdef sec z)} ∨
      ∃ f : Frm M, M.PrimForm i f.1 f.2 ∧ ∀ g : X.H, ¬ Bad (p := i) (X.k i) f g →
        Fintype.card (X.H ⧸ X.K) ≤ 2 * #{x | X.New i u (adef X.φ sec g x)} := by
  classical
  have := X.ar i
  let K' : Subgroup X.H := (M.kH ((i : ℕ) ^ X.m i)).subgroupOf X.H
  have : K'.Normal := (M.famH.normal _ (modp (X.hq i) _)).subgroupOf _
  let V := vker i (X.hq i) (X.m i) (X.stabN i u)
  let N' : Subgroup X.H := V.subgroupOf X.H
  have : N'.Normal := (vker_normal (X.lat_m i u)).subgroupOf _
  have hsurj : Function.Surjective X.φ := QuotientGroup.mk'_surjective _
  rcases defect_dich' hsurj hs K' N' (fun g hg => hg.1) (fun g hg => X.kh_m i hg)
    (X.r_coprime i) (fun g hg => X.pow_r i hg)
    (fun g hg => ⟨Subgroup.pow_mem _ hg _, vP_pow_mem (X.hq i) (X.stabN i u) (X.lat_m i u) hg⟩) with h | ⟨v, S, hv⟩
  · left
    rw [Fintype.card_prod, ← sq]
    refine h.le.trans (Nat.mul_le_mul_left _ (card_le_card fun z hz => ?_))
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact fun hn => hz ⟨X.kh_m i (sdef_mem_ker hs z), hn⟩
  right
  have hS : LSec X.H (X.hq i) (X.m i) (X.stabN i u) (X.ext v) := by
    refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg h hh => ?_, fun g hg hk => ?_⟩
    · rw [X.ext_coe v ⟨g, hg⟩]; exact (v _).2
    · rw [X.ext_coe v ⟨g, hg⟩]; exact hv.proj ⟨g, hg⟩
    · rw [X.ext_coe v ⟨g, hg⟩, X.ext_coe v ⟨h, hh⟩, X.ext_coe v ⟨g * h, mul_mem hg hh⟩]
      exact hv.mul ⟨g, hg⟩ ⟨h, hh⟩
    · rw [X.ext_coe v ⟨g, hg⟩]; exact hv.ker ⟨g, hg⟩ hk
  obtain ⟨f, hf, hf'⟩ := hS.exists_form (X.chart hO i) (X.hk' i i.2)
    (X.hk i i.2) (X.hm i i.2) lat_le_extN hA
  refine ⟨f, hf, fun g hg => (card_both hv.card (X.φ g)).trans
    (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))⟩
  obtain ⟨hx, hx'⟩ := mem_filter.1 hx
  simp only [mem_filter, mem_univ, true_and]
  intro hn
  have h1 := hv.adef_mem hsurj hx hx'
  refine hg (hf' g g.2 (sec x * sec (x⁻¹ * X.φ g) : X.H) ?_
    ⟨X.kh_m i (adef_mem_ker hs g x), hn⟩)
  rw [X.ext_coe]; exact h1

theorem N_cons (i : X.I) {t : ℕ} (u : Fin t → X.H) (g : X.H) :
    X.N i (Fin.cons g u) = extN i (X.k i) (Fin.cons (g : gen Ω) fun j => (u j : gen Ω)) := by
  unfold N; congr 1; ext1 j; induction j using Fin.cases <;> rfl

theorem wt_nonneg (i : X.I) : 0 ≤ X.wt i :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- The extraction system. -/
def sys (hO : ∀ i : X.I, ∀ x : PVec i M.𝔤.D, Dv (X.l i) x →
    ∃ g ∈ X.H, Dv (X.m i) (M.xP i g - x)) (sec : X.H ⧸ X.K → X.H)
    (hs : ∀ x, X.φ (sec x) = x) : ExtSys X.H (X.H ⧸ X.K) X.I (Frm M) where
  φ := X.φ
  sec := sec
  hs := hs
  w := X.wt
  w0 := X.wt_nonneg
  act u i := X.Act i u
  new u i g := X.New i u g
  pot u i := lsize (X.N i u) (extT (X.k i) + 1)
  pot0 i := lsize_nonneg _ _
  potMax := 20 * M.n
  potle u i := (lsize_le _ _).trans (by
    have := X.ar i
    rw [wt, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    have : (extT (X.k i) + 1 : ℝ) ≤ 20 * X.k i := by
      exact_mod_cast (show extT (X.k i) + 1 ≤ 20 * X.k i by omega)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) M.n])
  mono u g i := by rw [N_cons]; exact lsize_mono (extN_le_cons _) _
  gain u g i _ hg := by
    rw [N_cons]
    exact lsize_gain (extN_le_cons _) lat_le_extN (dv_vP (X.hq i) _) (mem_extN_cons _) hg
  V i := Fin M.n → ZMod ((i : ℕ) ^ (extT (X.k i) + 1))
  val i g := resOf _ (M.vP i g)
  W u i := img (divN (X.k i) (X.N i u)) _
  new_iff u i g := not_congr (resOf_mem lat_le_divN_extN (dv_vP (X.hq i) _)).symm
  val_bprod i _ v hv b := by
    have := X.ar i
    unfold bprod
    rw [show ((List.ofFn fun j => if b j then v j else 1).prod : gen Ω) =
      (List.ofFn fun j => if b j then (v j : gen Ω) else 1).prod by
        rw [← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
        congr 2; ext1 j; simp only [Function.comp_apply]; split_ifs <;> rfl]
    exact resOf_prod (X.hq i) (by omega) _ (fun j => X.kh_m i (hv j)) b
  bad i f g := Bad (p := i) (X.k i) f g
  ok i f := M.PrimForm i f.1 f.2
  dich u i h := dich hO hs u i h

theorem map_ball {A : Set (gen Ω)} {C n : ℕ} {g : X.H}
    (hg : g ∈ ball {x : X.H | (x : gen Ω) ∈ ball A C} n) : (g : gen Ω) ∈ ball A (n * C) := by
  obtain ⟨l, hl, hl', rfl⟩ := hg
  rw [← Subgroup.coe_subtype, map_list_prod]
  have := prod_mem_ball (A := A) (C := C) (l.map X.H.subtype) fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rcases hl' x hx with h | h
    · exact h
    · simpa using inv_mem_ball h
  rw [List.length_map] at this
  exact ball_le (Nat.mul_le_mul_right C hl) this

open Classical in
/-- The weight of the primes of `U` at which `g` is bad. -/
def badw (U : Finset X.I) (f : X.I → Frm M) (g : gen Ω) : ℝ :=
  ∑ i ∈ U, if Bad (p := i) (X.k i) (f i) g then X.wt i else 0

/-- The seeds generate at `i`. -/
def Gen {t : ℕ} (u : Fin t → gen Ω) (i : X.I) : Prop := lat (extT (X.k i)) ≤ extN (M := M) i (X.k i) u

open Classical in
/-- Extracting seeds from a cover of `H`. -/
theorem seeds (hO : ∀ i : X.I, ∀ x : PVec i M.𝔤.D, Dv (X.l i) x →
    ∃ g ∈ X.H, Dv (X.m i) (M.xP i g - x)) {A : Set (gen Ω)} {C : ℕ}
    (hC : CoversIn X.H (M.kH (X.md X.m)) (ball A C)) {B : Set (gen Ω)}
    (hB : ∀ g ∈ B, g ∈ X.H ∧ g ∈ ball A C) {θ : ℝ} (hθ : 0 < θ)
    (hsel : ∀ (U : Finset X.I) (f : X.I → Frm M), (∀ i ∈ U, M.PrimForm i (f i).1 (f i).2) →
      ∃ g ∈ B, X.badw U f g ≤ θ / 2)
    (T : ℕ) (hT : 16 * (20 * M.n * ∑ i, X.wt i) < T * θ) :
    ∃ t ≤ T, ∃ u : Fin t → gen Ω,
      (∀ j, u j ∈ ball A ((vcost 2000 1 + 1) * C) ∧ u j ∈ M.kH (X.md X.m)) ∧
      ∑ i ∈ univ.filter fun i => ¬ X.Gen u i, X.wt i ≤ θ := by
  have hsec : ∀ x : X.H ⧸ X.K, ∃ y : X.H, (y : gen Ω) ∈ ball A C ∧ X.φ y = x := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective X.K x
    obtain ⟨y, hy, hy'⟩ := hC g g.2
    have hle : M.kH (X.md X.m) ≤ X.H := fun z hz => X.mem_md.2 fun p hp => by
      have := (X.hJ.mem hp).1
      exact KH.mono (X.hJ p hp).2 (X.mem_md.1 hz p hp) (by
        have := X.hk p hp; have := X.hm p hp; omega)
    have hyH : y ∈ X.H := by simpa using mul_mem g.2 (inv_mem (hle hy'))
    exact ⟨⟨y, hyH⟩, hy, QuotientGroup.eq.2 hy'⟩
  choose sec hsec hsec' using hsec
  let A' : Set X.H := {x | (x : gen Ω) ∈ ball A C}
  obtain ⟨t, ht, u, hu, hw⟩ := (X.sys hO sec hsec').seeds (A := A') (B := {x | (x : gen Ω) ∈ B})
    (C₀ := 1) (fun x => mem_ball (hsec x) le_rfl)
    (fun x hx => mem_ball (hB _ hx).2 one_le_two) hθ (fun U f hf => by
      obtain ⟨g, hg, hw⟩ := hsel U f hf
      exact ⟨⟨g, (hB g hg).1⟩, hg, hw⟩) T hT
  refine ⟨t, ht, fun j => u j, fun j => ⟨X.map_ball (hu j).1, ?_⟩, ?_⟩
  · exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (hu j).2)
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
      X.wt_nonneg i) hw
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩

end XSys

end

end Shared
