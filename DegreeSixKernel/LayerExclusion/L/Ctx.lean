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
public import DegreeSixKernel.LayerExclusion.L.Val
public import DegreeSixKernel.LayerExclusion.L.Ext
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Infrastructure for the exclusion of layers -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

/-- A level: a nonzero natural number. -/
abbrev Lev : Type := {n : ℕ // n ≠ 0}

/-- The level `1`. -/
def lev1 : Lev := ⟨1, one_ne_zero⟩

/-- Bounding the size of a quotient by a cover. -/
theorem card_le_of_cover {Δ Q : Type} [Group Δ] [Group Q] (f : Δ →* Q)
    (hf : Function.Surjective f) {ι : Type} [Finite ι] (c : ι → Δ)
    (h : ∀ x, ∃ i, f ((c i)⁻¹ * x) = 1) : Nat.card Q ≤ Nat.card ι := by
  refine Nat.card_le_card_of_surjective (fun i => f (c i)) fun q => ?_
  obtain ⟨x, rfl⟩ := hf q
  obtain ⟨i, hi⟩ := h x
  rw [map_mul, map_inv, inv_mul_eq_one] at hi
  exact ⟨i, hi⟩

/-! ## Levels -/

variable {Z : Setup}

theorem inKn_mono (hO : OrderApi Z) {v : Place} {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n)
    {g : Z.Gv v} (hg : Z.InKn v n g) : Z.InKn v m g := by
  have hm : m ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 h)
  exact hO.anti v _ _ g ((Nat.factorization_le_iff_dvd hm hn).2 h _) hg

theorem inKn_of_not_dvd {v : Place} {n : ℕ} (h : ¬ v.prime ∣ n) {g : Z.Gv v} :
    Z.InKn v n g ↔ Z.InK v 0 g := by
  rw [Setup.InKn, Nat.factorization_eq_zero_of_not_dvd h]

theorem inKn_pow {v : Place} (k : ℕ) {g : Z.Gv v} : Z.InKn v (v.prime ^ k) g ↔ Z.InK v k g := by
  rw [Setup.InKn, Nat.factorization_pow, Finsupp.smul_apply, (prime_prime v).factorization_self, smul_eq_mul, mul_one]

theorem not_dvd_pow_of_ne {v w : Place} (h : w ≠ v) (k : ℕ) : ¬ w.prime ∣ v.prime ^ k := fun hd =>
  h (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1
      ((prime_prime w).dvd_of_dvd_pow hd))))

theorem inK_one (v : Place) (k : ℕ) : Z.InK v k 1 := by
  change Z.InOv v k ((1 : Z.Dv v) - 1); rw [sub_self]; exact zero_mem _

theorem inKn_mul {v : Place} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {g : Z.Gv v} :
    Z.InKn v (m * n) g ↔ Z.InK v (m.factorization v.prime + n.factorization v.prime) g := by
  rw [Setup.InKn, Nat.factorization_mul hm hn, Finsupp.add_apply]

/-- Product of two levels. -/
def Lev.mul (m n : Lev) : Lev := ⟨m.1 * n.1, mul_ne_zero m.2 n.2⟩

/-! ## The context -/

/-- A completion with the hypotheses available for excluding layers. -/
structure Ctx (Z : Setup) where
  X : Completion Z
  hO : OrderApi Z
  api : X.Api
  loc : LocalApi Z
  mb : MetaBound Z
  dens : Density Z
  I : Invol Z
  sup : ∀ d : Datum, NoCover (d.Allowed I) (I.Good d.level)
  fg : Group.FG Z.Gamma

/-- The context of a completion. -/
def Ctx.mk' (h : Contract.LayerBase Z) (X : Completion Z) : Ctx Z :=
  ⟨X, h.1.1, (h.1.2.2.2 X).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.choose,
    h.2.2.2.2.1.choose_spec, h.2.2.2.2.2.2⟩

namespace Ctx

variable {Z : Setup} (W : Ctx Z)

/-- `K(n)`. -/
def K (n : Lev) : Subgroup W.X.A := (W.api.subgroup n.1 n.2).choose

theorem mem_Kn_iff {n : Lev} {x : W.X.A} : x ∈ W.X.Kn n.1 ↔ x ∈ W.K n := by
  rw [← SetLike.mem_coe, K, (W.api.subgroup n.1 n.2).choose_spec.1]

/-- `K`. -/
abbrev K1 : Subgroup W.X.A := W.K lev1

/-- `θ⁻¹(K)`. -/
abbrev Δ : Subgroup W.X.E := W.K1.comap W.X.θ

theorem mem_K {n : Lev} {x : W.X.A} : x ∈ W.K n ↔ ∀ v, Z.InKn v n.1 (W.X.comp v x) :=
  W.mem_Kn_iff.symm

theorem mem_K1 {x : W.X.A} : x ∈ W.K1 ↔ ∀ v, Z.InK v 0 (W.X.comp v x) :=
  W.mem_K.trans (forall_congr' fun _ => by simp [Setup.InKn, lev1])

theorem mem_Δ {e : W.X.E} : e ∈ W.Δ ↔ W.X.θ e ∈ W.K1 := Iff.rfl

theorem K_le (n : Lev) : W.K n ≤ W.K1 := fun _ hx =>
  W.mem_K1.2 fun v => W.hO.anti v _ _ _ (Nat.zero_le _) (W.mem_K.1 hx v)

theorem conj_mem_K {n : Lev} {k h : W.X.A} (hk : k ∈ W.K1) (hh : h ∈ W.K n) :
    k * h * k⁻¹ ∈ W.K n := (W.api.subgroup n.1 n.2).choose_spec.2.2 k (W.mem_Kn_iff (n := lev1).2 hk) h hh

theorem conj_mem_K' {n : Lev} {k h : W.X.A} (hk : k ∈ W.K1) (hh : h ∈ W.K n) :
    k⁻¹ * h * k ∈ W.K n := by simpa using W.conj_mem_K (inv_mem hk) hh

theorem isOpen_K (n : Lev) : IsOpen (W.K n : Set W.X.A) := (W.api.subgroup n.1 n.2).choose_spec.2.1

theorem isOpen_Δ : IsOpen (W.Δ : Set W.X.E) := (W.isOpen_K lev1).preimage W.X.continuous_θ

theorem isCompact_Δ : IsCompact (W.Δ : Set W.X.E) := by
  convert W.X.compact using 1
  ext e; exact W.mem_K1

instance : CompactSpace W.Δ := isCompact_iff_compactSpace.1 W.isCompact_Δ

instance : CompactSpace W.X.C := isCompact_iff_compactSpace.1 W.api.compact_C

theorem exists_K_sub {U : Set W.X.A} (hU : U ∈ 𝓝 (1 : W.X.A)) :
    ∃ n : Lev, (W.K n : Set W.X.A) ⊆ U := by
  obtain ⟨m, hm, h⟩ := (W.X.basisA U).1 hU
  exact ⟨⟨m, hm⟩, fun x hx => h (W.mem_Kn_iff (n := ⟨m, hm⟩).2 hx)⟩

theorem exists_K_le {U : Subgroup W.X.A} (hU : IsOpen (U : Set W.X.A)) :
    ∃ n : Lev, W.K n ≤ U := W.exists_K_sub (hU.mem_nhds (one_mem _))

/-- The image of an open subgroup is open. -/
theorem isOpen_map {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E)) :
    IsOpen (U.map W.X.θ : Set W.X.A) := W.X.isOpenMap_θ _ hU

theorem K_anti {m n : Lev} (h : m.1 ∣ n.1) : W.K n ≤ W.K m := fun _ hx =>
  W.mem_K.2 fun v => inKn_mono W.hO n.2 h (W.mem_K.1 hx v)

/-- `Γ → θ⁻¹(K)`. -/
def gam : Z.Gamma →* W.Δ :=
  (W.X.ι.comp (Subgroup.subtype _)).codRestrict W.Δ fun g =>
    (W.mem_Kn_iff (n := lev1)).1 ((W.api.mem_gamma g).1 g.2)

theorem coe_gam (g : Z.Gamma) : (W.gam g : W.X.E) = W.X.ι g := rfl

theorem comp_gam (g : Z.Gamma) (v : Place) : W.X.comp v (W.X.θ (W.gam g)) = Z.toLoc v g :=
  W.X.θ_ι g v

theorem C_le_Δ : W.X.C ≤ W.Δ := fun c hc => by
  rw [mem_Δ, show W.X.θ c = 1 from hc]; exact one_mem _

/-- `C → θ⁻¹(K)`. -/
def cΔ : W.X.C →* W.Δ := Subgroup.inclusion W.C_le_Δ

theorem θ_cΔ (c : W.X.C) : W.X.θ (W.cΔ c) = 1 := c.2

/-- A lift of an element of `K`. -/
def lift (x : W.K1) : W.Δ := ⟨Function.surjInv W.X.surjective_θ x, by
  rw [mem_Δ, Function.surjInv_eq W.X.surjective_θ]; exact x.2⟩

theorem θ_lift (x : W.K1) : W.X.θ (W.lift x) = x := Function.surjInv_eq W.X.surjective_θ _

/-- Continuous quotients of `θ⁻¹(K)` are quotients of `Γ`. -/
theorem surj_gam {Q : Type} [Group Q] (f : W.Δ →* Q) (hf : Function.Surjective f)
    {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E))
    (hker : ∀ e : W.Δ, (e : W.X.E) ∈ U → f e = 1) : Function.Surjective (f.comp W.gam) := by
  intro q
  obtain ⟨e, rfl⟩ := hf q
  have hd : (e : W.X.E) ∈ closure (Set.range W.X.ofG) :=
    W.api.dense ((W.mem_Kn_iff (n := lev1)).2 e.2)
  have hO : IsOpen {x : W.X.E | (e : W.X.E)⁻¹ * x ∈ U} := hU.preimage (by fun_prop)
  obtain ⟨_, hc, g, rfl⟩ := mem_closure_iff.1 hd _ hO (by simp)
  have := hker (e⁻¹ * W.gam g) hc
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact ⟨g, this.symm⟩

/-! ### Splitting off one place -/

/-- The part of `x` outside `v`. -/
def out (v : Place) : W.X.A →* W.X.A where
  toFun x := (W.X.incl v (W.X.comp v x))⁻¹ * x
  map_one' := by simp
  map_mul' x y := W.X.ext _ _ fun w => by
    by_cases h : w = v
    · subst h; simp [W.X.comp_incl]
    · simp [W.X.comp_incl_ne v w h]

theorem comp_out (v : Place) (x : W.X.A) : W.X.comp v (W.out v x) = 1 := by
  change W.X.comp v (_ * x) = 1; simp [W.X.comp_incl]

theorem comp_out_ne {v w : Place} (h : w ≠ v) (x : W.X.A) :
    W.X.comp w (W.out v x) = W.X.comp w x := by
  change W.X.comp w (_ * x) = _; simp [W.X.comp_incl_ne v w h]

theorem incl_mul_out (v : Place) (x : W.X.A) :
    W.X.incl v (W.X.comp v x) * W.out v x = x := mul_inv_cancel_left _ _

theorem out_incl (v : Place) (g : Z.Gv v) : W.out v (W.X.incl v g) = 1 := by
  change (W.X.incl v (W.X.comp v (W.X.incl v g)))⁻¹ * _ = 1
  rw [W.X.comp_incl, inv_mul_cancel]

theorem out_of_eq_one {v : Place} {x : W.X.A} (h : W.X.comp v x = 1) : W.out v x = x := by
  change (W.X.incl v (W.X.comp v x))⁻¹ * x = x
  rw [h, map_one, inv_one, one_mul]

theorem commute_out (v : Place) (g : Z.Gv v) (x : W.X.A) :
    Commute (W.X.incl v g) (W.out v x) := W.api.commute v g _ (W.comp_out v x)

theorem out_mem_K {n : Lev} {x : W.X.A} (hx : x ∈ W.K n) (v : Place) : W.out v x ∈ W.K n :=
  W.mem_K.2 fun w => by
    by_cases h : w = v
    · subst h; rw [comp_out]; exact inK_one _ _
    · rw [W.comp_out_ne h]; exact W.mem_K.1 hx w

theorem incl_mem_K {n : Lev} {v : Place} {g : Z.Gv v} :
    W.X.incl v g ∈ W.K n ↔ Z.InKn v n.1 g := by
  rw [mem_K]
  refine ⟨fun h => by simpa [W.X.comp_incl] using h v, fun hg w => ?_⟩
  by_cases h : w = v
  · subst h; rwa [W.X.comp_incl]
  · rw [W.X.comp_incl_ne v w h]; exact inK_one _ _

theorem incl_mem_K1 {v : Place} {g : Z.Gv v} : W.X.incl v g ∈ W.K1 ↔ Z.InK v 0 g :=
  by
  rw [incl_mem_K]; simp [Setup.InKn, lev1]

theorem conj_incl (v : Place) (x : W.X.A) (g : Z.Gv v) :
    x * W.X.incl v g * x⁻¹ = W.X.incl v (W.X.comp v x * g * (W.X.comp v x)⁻¹) := by
  refine W.X.ext _ _ fun w => ?_
  by_cases h : w = v
  · subst h; simp [W.X.comp_incl]
  · simp [W.X.comp_incl_ne v w h]

theorem normal_range (v : Place) : (W.X.incl v).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨g, rfl⟩ x
  exact ⟨_, (W.conj_incl v x g).symm⟩

/-- `K(n)` outside `v`. -/
def Uo (v : Place) (n : Lev) : Subgroup W.X.A := W.K n ⊓ (W.X.comp v).ker

theorem mem_Uo {v : Place} {n : Lev} {x : W.X.A} :
    x ∈ W.Uo v n ↔ x ∈ W.K n ∧ W.X.comp v x = 1 := Iff.rfl

theorem out_mem_Uo {v : Place} {n : Lev} {x : W.X.A} (hx : x ∈ W.K n) :
    W.out v x ∈ W.Uo v n := ⟨W.out_mem_K hx v, W.comp_out v x⟩

theorem conj_mem_Uo {v : Place} {n : Lev} {k h : W.X.A} (hk : k ∈ W.K1) (hh : h ∈ W.Uo v n) :
    k * h * k⁻¹ ∈ W.Uo v n :=
  ⟨W.conj_mem_K hk hh.1, (W.X.comp v).normal_ker.conj_mem _ hh.2 k⟩

/-- A cover of `K` outside `v` by cosets of `K(n)`. -/
theorem exists_cover_out (v : Place) (n : Lev) :
    ∃ T : Finset W.X.A, (∀ c ∈ T, c ∈ W.Uo v lev1) ∧
      ∀ x ∈ W.K1, ∃ c ∈ T, c⁻¹ * W.out v x ∈ W.Uo v n := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_cover (U := (W.K n).comap W.X.θ) W.isCompact_Δ
    ((W.isOpen_K n).preimage W.X.continuous_θ)
  let T' := T.filter fun e => e ∈ W.Δ
  refine ⟨T'.image fun e => W.out v (W.X.θ e), fun c hc => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
    exact W.out_mem_Uo (Finset.mem_filter.1 he).2
  · obtain ⟨e, he, hc⟩ := hT _ (W.lift ⟨x, hx⟩).2
    have hc' : (W.X.θ e)⁻¹ * x ∈ W.K n := by
      have : W.X.θ (e⁻¹ * W.lift ⟨x, hx⟩) ∈ W.K n := hc
      rwa [map_mul, map_inv, θ_lift] at this
    have heK : e ∈ W.Δ := by
      have := mul_mem hx (inv_mem (W.K_le n hc'))
      rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨he, heK⟩), ?_⟩
    rw [← map_inv, ← map_mul]; exact W.out_mem_Uo hc'

/-- `Γ(n)` is the preimage of `K(n)`. -/
theorem gam_mem_K {n : Lev} {g : Z.Gamma} : W.X.θ (W.gam g) ∈ W.K n ↔ Z.InNO n.1 (Z.elt g - 1) :=
  W.mem_Kn_iff.symm.trans (W.api.mem_cong _ n.2 g).symm

/-- Some `K(n)` lies in the image of an open subgroup of `E`. -/
theorem exists_K_le_map {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E)) :
    ∃ n : Lev, W.K n ≤ U.map W.X.θ := W.exists_K_le (W.isOpen_map hU)

/-- A lift. -/
def lft (x : W.X.A) : W.X.E := Function.surjInv W.X.surjective_θ x

@[simp] theorem θ_lft (x : W.X.A) : W.X.θ (W.lft x) = x := Function.surjInv_eq _ _

/-- The local group at `v` has no proper finite-index subgroup. -/
theorem noFiniteIndex_range {v : Place} (hv : ¬ Z.An v) :
    ∀ H : Subgroup (W.X.incl v).range, H.FiniteIndex → H = ⊤ := fun H hH => by
  have := hH
  have hf := (W.X.incl v).rangeRestrict_surjective
  rw [← Subgroup.map_comap_eq_self_of_surjective hf H,
    W.loc.no_finite_index v hv (H.comap _) inferInstance, Subgroup.map_top_of_surjective _ hf]

end Ctx

end

end LayerExclusion.L
end
