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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.LocAut

/-! The transfer at ramified places and the one-place theorem. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

open Polynomial (C X eval_sub eval_C derivative_sub derivative_C)

section Loc
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

theorem prod_shift' {E : Type} [Field E] {s : E ≃+* E} {n : ℕ} (hn : s ^ n = 1) (f : E → E)
    (x : E) : ∏ i ∈ Finset.range n, f (s ((s ^ i) x)) = ∏ i ∈ Finset.range n, f ((s ^ i) x) := by
  simp only [← re_pow_succ]
  rcases n with _ | n
  · rfl
  rw [Finset.prod_range_succ, hn, Finset.prod_range_succ' (fun i => f ((s ^ i) x)) n, pow_zero]

theorem Tr.map {G H : Type} [CommGroup G] [CommGroup H] {s t : G →* G} {s' t' : H →* H} {l : ℕ}
    {a x y : G} (T : Tr s t l a x y) (φ : G →* H) (hs : ∀ x, φ (s x) = s' (φ x))
    (ht : ∀ x, φ (t x) = t' (φ x)) : Tr s' t' l (φ a) (φ x) (φ y) :=
  ⟨by rw [← map_cn s φ s' hs, T.nrm], by rw [← ht, ← hs, ← map_div, ← map_div, T.rel]⟩

theorem Iso.ord_cn {E : Type} [Field E] [Algebra F E] {P : Pl F E} {s : E ≃+* E} (h : Iso P s)
    (n : ℕ) (x : Eˣ) : P.ord (cn (au s) n x) = n * P.ord x :=
  ord_cn_inv P _ (fun x => h.ord x) n x

variable {w : Pl F L} {g : Gal(L/K)} (hg : g • w = w)

/-- A deep unit is the norm of an element fixed by every automorphism commuting with `g` and
fixing `θ` and `a`. -/
theorem exists_deep_pre {n : ℕ} (hn : g ^ n = 1) {θ : L} (hθ : Deep w 0 θ)
    (h0 : tr g.toRingEquiv n θ ≠ 0) {d : ℕ} (hd : w.ord (tr g.toRingEquiv n θ) = d) (a : Lˣ)
    (hga : gal g a = a) (ha : Deep w (2 * d + 1) ((a : L) - 1)) :
    ∃ c : w.Completionˣ, cn (au (cAut g hg)) n c = toC w a ∧
      ∀ (g' : Gal(L/K)) (hg' : g' • w = w), g * g' = g' * g → g' θ = θ → gal g' a = a →
        au (cAut g' hg') c = c := by
  set s := cAut g hg with hsdef
  set θ' := algebraMap L w.Completion θ with hθdef
  set a' := algebraMap L w.Completion a with hadef
  have hs : Iso (cp w) s := cAut_iso hg
  have hθ' : Deep (cp w) 0 θ' := deep_C.2 hθ
  have ha' : Deep (cp w) (2 * d + 1) (a' - 1) := by
    rw [hadef, ← map_one (algebraMap L w.Completion), ← map_sub]; exact deep_C.2 ha
  have ha0 : Deep (cp w) 0 a' := deep_of_le_ord (ord_eq_zero_of_deep ha' (by omega)).ge
  have hev : ∀ t, (npol s n θ' - C a').eval t =
      (∏ i ∈ Finset.range n, (1 + (s ^ i) θ' * t)) - a' :=
    fun t => by rw [eval_sub, eval_C, eval_npol]
  have hder : (npol s n θ' - C a').derivative.eval 0 =
      algebraMap L w.Completion (tr g.toRingEquiv n θ) := by
    rw [derivative_sub, derivative_C, sub_zero, npol_der, tr_cAut]
  obtain ⟨t, ht, ht1, hfix⟩ := newton_fix w (f := npol s n θ' - C a')
    ((npol_int hs hθ' n).sub (ClassField.Nw.DeepP.C ha0)) deep_zero (d := d)
    (by rw [hder]; exact (map_ne_zero _).2 h0) (by omega)
    (by rw [hder, ord_C, hd])
    (by rw [eval_sub, eval_C, npol_zero, ← neg_sub]; exact ha'.neg.mono (by omega))
  rw [hev, sub_eq_zero] at ht
  rw [sub_zero] at ht1
  have hc1 : Deep (cp w) 1 (1 + θ' * t - 1) := by
    rw [add_sub_cancel_left]; exact (hθ'.mul ht1).mono (by omega)
  have hc0 : 1 + θ' * t ≠ 0 :=
    (ord_eq_of_deep_sub (x := 1 + θ' * t) one_ne_zero (by simpa using hc1)).1
  have hsn : s ^ n = 1 := (cAut_pow_eq_one hg).2 hn
  have hsa : s a' = a' := by
    rw [hsdef, hadef, cAut_apply]; exact congrArg _ (congrArg Units.val hga)
  have hst : s t = t := hfix s hs (map_zero _) fun y => by
    rw [hev, hev, map_sub, map_prod, hsa]
    congr 1
    simp only [map_add, map_one, map_mul]
    exact (prod_shift' hsn (fun z => 1 + z * s y) θ').symm
  refine ⟨Units.mk0 _ hc0, Units.ext ?_, fun g' hg' hc h1 h2 => Units.ext ?_⟩
  · rw [coe_cn, coe_toC, ← hadef, ← ht]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_mk0, map_add, map_one, map_mul, re_pow_fix hst]
  · have e1 : cAut g' hg' θ' = θ' := by rw [hθdef, cAut_apply, h1]
    have e2 : cAut g' hg' a' = a' := by
      rw [hadef, cAut_apply]; exact congrArg _ (congrArg Units.val h2)
    have e3 : cAut g' hg' t = t := hfix _ (cAut_iso hg') (map_zero _) fun y => by
      rw [hev, hev, map_sub, map_prod, e2]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_add, map_one, map_mul, re_comm (fun x => (cAut_comm hg hg' hc x).symm), e1]
    rw [coe_au, Units.val_mk0, map_add, map_one, map_mul, e1, e3]

theorem cn_mem {G : Type} [CommGroup G] {s : G →* G} {H : Subgroup G} (hs : ∀ x ∈ H, s x ∈ H)
    {x : G} (hx : x ∈ H) (n : ℕ) : cn s n x ∈ H := by
  induction n with
  | zero => rw [cn_zero]; exact one_mem _
  | succ n ih => rw [cn_succ']; exact mul_mem hx (hs _ ih)

theorem cAut_mem_cC {e : ℕ} {x : w.Completionˣ} (hx : x ∈ cC w e) : au (cAut g hg) x ∈ cC w e := by
  rw [mem_cC] at *
  rw [coe_au, ← map_one (cAut g hg), ← map_sub]
  exact (cAut_iso hg).deep.2 hx

/-- A local preimage gives approximate global preimages. -/
theorem exists_approx_pre (n : ℕ) {a : Lˣ} {c : w.Completionˣ}
    (hc : cn (au (cAut g hg)) n c = toC w a) (e : ℕ) :
    ∃ y : Lˣ, a / cn (gal g) n y ∈ cong {w} e := by
  obtain ⟨y, hy⟩ := exists_near_mul w c e
  refine ⟨y, toC_mem_cC.1 ?_⟩
  rw [map_div, ← cn_cAut hg, ← hc, ← map_div]
  exact cn_mem (fun _ => cAut_mem_cC hg) hy n

/-- If `a` has a local preimage fixed by `g'`, the transfer element has the order of a fixed
global element. -/
theorem exists_fix_ord {n f : ℕ} (hn : 0 < n) (ho : orderOf g = n) {g' : Gal(L/K)}
    (hg' : g' • w = w) (hcomm : g * g' = g' * g) (hf : g' ^ f = 1) {a x y : Lˣ}
    (T : Tr (gal g) (gal g') n a x y) {c : w.Completionˣ}
    (hc : cn (au (cAut g hg)) n c = toC w a) (hc' : au (cAut g' hg') c = c) :
    ∃ z : L, g z = z ∧ w.ord y = w.ord z := by
  have ho' := (orderOf_cAut hg).trans ho
  have T' := T.map (toC w) (fun x => (au_cAut hg x).symm) (fun x => (au_cAut hg' x).symm)
  obtain ⟨z, hz⟩ := h90 _ hn ho' (toC w x / c) (by rw [map_div, T'.nrm, hc, div_self'])
  obtain ⟨h1, h2⟩ := Tr.fixed (f := f) (d := 1) T'
    (fun x => Units.ext (cAut_comm hg hg' hcomm x))
    (au_pow_self ((cAut_pow_eq_one hg').2 hf)) hz (by rw [hc']; simp)
  set u := toC w y / (au (cAut g' hg') z / z * 1) with hu
  have hord : (cp w).ord u = w.ord y := by
    rw [hu, ord_divU, ord_mulU, ord_divU, coe_au, (cAut_iso hg').ord, sub_self, ord_oneUA,
      ord_toC]; simp
  obtain ⟨z', hz1, hz2⟩ := exists_near_fix hg hn ho (au_fix.1 h1) ((cp w).ord u + 1)
  refine ⟨z', hz1, ?_⟩
  rw [← hord, ← ord_C w z']
  exact (ord_eq_of_deep_sub u.ne_zero (by simpa using hz2.neg)).2.symm

end Loc

theorem it_gal {K L : Type} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) (i : ℕ) :
    it (gal σ) i = gal (σ ^ i) := MonoidHom.ext (giter σ i)

theorem smul_pow_fix {G X : Type} [Group G] [MulAction G X] {g : G} {x : X} (h : g • x = x)
    (i : ℕ) : (g ^ i) • x = x :=
  MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 h) i)

namespace Bi

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] [FiniteDimensional K M] [FF F K] [FF F M] [Finite F] [IsGalois K M]
attribute [local instance] algC
variable (B : Bi F K M)

/-- `θ` witnesses that units of depth `2 d + 1` at `W` are local norms. -/
def Wit (W : Pl F M) (θ : M) (d : ℕ) : Prop :=
  B.τ θ = θ ∧ Deep W 0 θ ∧ tr B.σ.toRingEquiv B.l θ ≠ 0 ∧ W.ord (tr B.σ.toRingEquiv B.l θ) = d

/-- `a` is deep enough at `W`. -/
def IsDeep (W : Pl F M) (a : Kˣ) : Prop :=
  ∃ θ d, B.Wit W θ d ∧ Deep W (2 * d + 1) ((inc K M a : M) - 1)

variable {B}

theorem fix_τ {W : Pl F M} (hσ : B.σ • W = W) : (B.τ ^ B.β (dn K W)) • W = W := by
  obtain ⟨α, hα⟩ := B.exists_frob W
  have h := hα.1
  rw [mul_smul] at h
  have := congrArg ((B.σ ^ α)⁻¹ • ·) h
  simp only [inv_smul_smul] at this
  rw [this, inv_smul_eq_iff, smul_pow_fix hσ]

theorem IsDeep.pre {W : Pl F M} (hσ : B.σ • W = W) {a : Kˣ} (h : B.IsDeep W a) (e : ℕ) :
    ∃ y : Mˣ, inc K M a / cn (gal B.σ) B.l y ∈ cong {W} e := by
  obtain ⟨θ, d, ⟨-, h1, h2, h3⟩, h4⟩ := h
  obtain ⟨c, hc, -⟩ := exists_deep_pre hσ B.σ_pow h1 h2 h3 _ (gal_inc _ _) h4
  exact exists_approx_pre hσ _ hc e

theorem IsDeep.dvd {a b : Kˣ} {x y : Mˣ} (T : Tr (gal B.σ) (gal B.τ) B.l (inc K M a) x y)
    (hb : cn (gal B.τ) B.m y = inc K M b) {W : Pl F M} (he : ram K W = B.l) (hσ : B.σ • W = W)
    (hm : B.β (dn K W) ∣ B.m) (h : B.IsDeep W a) :
    (B.m : ℤ) ∣ B.β (dn K W) * (dn K W).ord b := by
  obtain ⟨θ, d, ⟨hτ, h1, h2, h3⟩, h4⟩ := h
  obtain ⟨c, hc, hc'⟩ := exists_deep_pre hσ B.σ_pow h1 h2 h3 _ (gal_inc _ _) h4
  obtain ⟨f, hf⟩ := hm
  have T' := T.rel_iter B.c (B.β (dn K W))
  rw [it_gal] at T'
  have hper : (B.τ ^ B.β (dn K W)) ^ f = 1 := by rw [← pow_mul, ← hf, B.τ_pow]
  have hθ : (B.τ ^ B.β (dn K W)) θ = θ := by
    rw [AlgEquiv.coe_pow]; exact Function.iterate_fixed hτ _
  obtain ⟨z, hz, hzo⟩ := exists_fix_ord hσ B.l_pos B.orderOf_σ (fix_τ hσ)
    (B.commute.pow_right _).eq hper T' hc (hc' _ _ (B.commute.pow_right _).eq hθ (gal_inc _ _))
  obtain ⟨k, hk⟩ := B.fix_ord W z he hσ hz
  have h5 := ord_cn_inv W (gal (B.τ ^ B.β (dn K W))) (fun x => ord_dec (fix_τ hσ) x) f
    (cn (gal B.τ) (B.β (dn K W)) y)
  rw [← it_gal, cn_mul, ← hf, hb, ord_inc, he, hzo, hk] at h5
  have h6 : (dn K W).ord b = f * k :=
    mul_left_cancel₀ (by exact_mod_cast B.l_pos.ne' : (B.l : ℤ) ≠ 0) (by rw [h5]; ring)
  exact ⟨k, by rw [h6, hf]; push_cast; ring⟩

/-- The one-place theorem at an unramified place. -/
theorem one_place (a : Kˣ) (W₀ : Pl F M) (he₀ : ram K W₀ = 1) {α : ℕ}
    (hα : IsFrob K W₀ (B.σ ^ α * B.τ ^ B.β (dn K W₀)))
    (hm : ∀ W : Pl F M, (ram K W ≠ 1 ∨ (dn K W).ord a ≠ 0) →
      B.l * B.β (dn K W) ∣ B.m)
    (hdeep : ∀ W : Pl F M, ram K W ≠ 1 → B.IsDeep W a)
    (hunr : ∀ W : Pl F M, ram K W = 1 → dn K W ≠ dn K W₀ → ∀ γ : ℕ,
      IsFrob K W (B.σ ^ γ * B.τ ^ B.β (dn K W)) → (B.l : ℤ) ∣ γ * (dn K W).ord a) :
    (B.l : ℤ) ∣ α * (dn K W₀).ord a := by
  obtain ⟨x, hx⟩ := B.hasse a fun W e hσ h => by
    by_cases he : ram K W = 1
    · exact absurd hσ (B.not_fix he (hm W (Or.inr (h.resolve_left (not_not.2 he)))))
    · exact (hdeep W he).pre hσ e
  obtain ⟨y, b, T, hb⟩ := B.exists_tr a hx
  rw [B.dvd_iff (B.grid T hb he₀ hα)]
  refine B.dvd_of_forall_ne b _ fun w hw => ?_
  obtain ⟨W, rfl⟩ : ∃ W : Pl F M, dn K W = w := ⟨_, dn_abv w⟩
  rcases B.ram_cases W with he | ⟨he, hσ⟩
  · obtain ⟨γ, hγ⟩ := B.exists_frob W
    exact (B.dvd_iff (B.grid T hb he hγ)).1 (hunr W he hw γ hγ)
  · have hne : ram K W ≠ 1 := he ▸ B.prime.ne_one
    exact (hdeep W hne).dvd T hb he hσ ((dvd_mul_left _ _).trans (hm W (Or.inl hne)))

end Bi

end

end ClassField
