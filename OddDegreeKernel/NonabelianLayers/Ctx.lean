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

public import OddDegreeKernel.NonabelianLayers.Torus
public import OddDegreeKernel.NonabelianLayers.Endgame
import all OddDegreeKernel.NonabelianLayers.Torus

/-! # Infrastructure for the exclusion of layers -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs Filter Topology

/-- A level: a nonzero natural number. -/
abbrev Lev : Type := {n : ℕ // n ≠ 0}

/-- The level `1`. -/
def lev1 : Lev := ⟨1, one_ne_zero⟩

/-- A compact set is covered by finitely many cosets of an open subgroup. -/
theorem exists_finite_cover {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} (hS : IsCompact S) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ T : Finset G, ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ U := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun x => {y | x⁻¹ * y ∈ U})
    (fun x => hU.preimage (continuous_const.mul continuous_id))
    fun s _ => Set.mem_iUnion.2 ⟨s, by simp⟩
  refine ⟨T, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (hT hs)
  exact ⟨t, ht, h⟩

/-! ## The endgame -/

theorem false_of_windows {Γ ι : Type} [Group Γ] {s : Finset ι} {good : ι → Set Γ}
    (hcrit : NoCover s good) (h : ∀ v ∈ s, Windows (good v)) : False := by
  classical
  choose! d hd using fun v hv => (h v hv).eventually
  set D := s.sup d
  have hall : ∀ᶠ T in atTop, ∀ v ∈ s, ∃ (W : Window Γ) (Inv : Set W.Q),
      Real.log (Nat.card W.Q) ≤ T ^ ((d v : ℝ) + 1) ∧
      (Nat.card Inv : ℝ) ≤ Real.exp (-T) * Nat.card W.Q ∧ good v ⊆ W.pr ⁻¹' Inv :=
    (eventually_all_finset s).2 hd
  obtain ⟨T, ⟨v, hv, hno⟩, hT, hT1⟩ :=
    ((hcrit ((D : ℝ) + 1) (by positivity)).and (hall.and (eventually_ge_atTop (1 : ℝ)))).exists
  obtain ⟨W, Inv, h1, h2, h3⟩ := hT v hv
  refine hno W.Q W.pr W.surj Inv (h1.trans ?_) h2 h3
  have : d v ≤ D := Finset.le_sup hv
  exact Real.rpow_le_rpow_of_exponent_le hT1 (by gcongr)

/-- A window from a homomorphism `f : Δ →* Q` onto a finite group and a normal subgroup `B`
of `Q`. -/
def mkWindow {Γ Δ Q : Type} [Group Γ] [Group Δ] [Group Q] [Finite Q] (g : Γ →* Δ) (f : Δ →* Q)
    (hf : Function.Surjective (f.comp g)) (B : Subgroup Q) [B.Normal] : Window Γ where
  Q := Q
  P := Q ⧸ B
  pr := f.comp g
  surj := hf
  q := QuotientGroup.mk' B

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

theorem level_ne (d : Datum Z) : d.level ≠ 0 :=
  mul_ne_zero d.mfix_pos (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (prime_prime v).ne_zero)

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

/-- Choose a datum inside an infinite set of places, avoiding a finite set and the divisors
of `mfix`. -/
theorem exists_datum {S : Set Place} (hS : S.Infinite) (hram : ∀ v ∈ S, ¬ Z.Ram v)
    (V₀ : Finset Place) {mfix : ℕ} (hm : mfix ≠ 0) (m k0 : ℕ) :
    ∃ d : Datum Z, d.Qv.card = m ∧ d.mfix = mfix ∧ k0 ≤ d.k0 ∧
      ∀ v ∈ d.Qv, v ∈ S ∧ v ∉ V₀ := by
  classical
  have h30 : Z.n.factorial * mfix ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) hm
  have hinf : (S \ ((V₀ : Set Place) ∪ {v | v.prime ∣ Z.n.factorial * mfix})).Infinite :=
    hS.diff ((Finset.finite_toSet _).union (Ord.finite_dvd h30))
  obtain ⟨T, hT, hc⟩ := hinf.exists_subset_card_eq m
  have hnd : ∀ v ∈ T, ¬ v.prime ∣ Z.n.factorial * mfix := fun v hv hd => (hT hv).2 (Or.inr hd)
  refine ⟨⟨T, max k0 1, mfix, fun v hv => ⟨?_, hram v (hT hv).1⟩, le_max_right _ _, hm,
    fun v hv hd => hnd v hv (hd.mul_left _)⟩, hc, rfl, le_max_left _ _, fun v hv =>
    ⟨(hT hv).1, fun h => (hT hv).2 (Or.inl h)⟩⟩
  by_contra hlt
  exact hnd v hv ((Nat.dvd_factorial (prime_prime v).pos (not_lt.1 hlt)).mul_right _)

/-! ## The context -/

/-- A completion with the hypotheses available for excluding layers. -/
structure Ctx (Z : Setup) where
  X : Completion Z
  hO : OrderApi Z
  api : X.Api
  diag : GoodDiag Z
  nocentral : NoCentral Z
  moving : Moving Z
  supply : Supply Z

def Ctx.mk' (h : Contract.LayerBase Z) (X : Completion Z) : Ctx Z :=
  ⟨X, h.1.1, (h.1.2.2.2 X).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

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

/-! ### Choosing places -/

theorem exists_datum' {N : Subgroup W.X.E} (hN : W.X.IsLayer N) (hc : ¬ W.X.Central N)
    (V₀ : Finset Place) {mfix : ℕ} (hm : mfix ≠ 0) (k0 : ℕ) :
    ∃ d : Datum Z, NoCover d.Qv d.Good ∧ d.mfix = mfix ∧ k0 ≤ d.k0 ∧
      ∀ v ∈ d.Qv, ¬ W.X.InZ N v ∧ v ∉ V₀ := by
  obtain ⟨m, -, hsup⟩ := W.supply
  obtain ⟨d, hd, h1, h2, h3⟩ := exists_datum (W.moving W.X N hN hc) (fun v hv => hv.1) V₀ hm m k0
  exact ⟨d, hsup d hd, h1, h2, fun v hv => ⟨(h3 v hv).1.2, (h3 v hv).2⟩⟩

theorem gam_mem_K {d : Datum Z} {v : Place} {t : Z.Gamma} (ht : t ∈ d.Good v) :
    W.X.θ (W.gam t) ∈ W.K ⟨d.level, level_ne d⟩ :=
  (W.mem_Kn_iff (n := ⟨d.level, level_ne d⟩)).1 ((W.api.mem_cong _ (level_ne d) t).1 ht.1)

end Ctx

/-! ## The context at one place -/

/-- One place of a datum, with a matrix model. -/
structure Site {Z : Setup} (W : Ctx Z) where
  d : Datum Z
  v : Place
  hv : v ∈ d.Qv
  M : MatModel Z v

def Ctx.site {Z : Setup} (W : Ctx Z) (d : Datum Z) {v : Place} (hv : v ∈ d.Qv) : Site W :=
  ⟨d, v, hv, (W.hO.model v (d.adm v hv).2).some⟩

namespace Site

variable {Z : Setup} {W : Ctx Z} (S : Site W)

/-- `G_v ≅ SL_n(ℚ_v)`. -/
def e : Z.Gv S.v ≃* G3 Z S.v := S.M.e.trans (rsl Z S.v)

/-- `SL_n(ℚ_v) → G(𝔸_f)`. -/
def inc : G3 Z S.v →* W.X.A := (W.X.incl S.v).comp S.e.symm.toMonoidHom

/-- `G(𝔸_f) → SL_n(ℚ_v)`. -/
def cmp : W.X.A →* G3 Z S.v := S.e.toMonoidHom.comp (W.X.comp S.v)

/-- The part outside `v`. -/
abbrev out : W.X.A →* W.X.A := W.out S.v

theorem cmp_inc (g : G3 Z S.v) : S.cmp (S.inc g) = g := by
  change S.e (W.X.comp S.v (W.X.incl S.v _)) = g
  rw [W.X.comp_incl]; exact S.e.apply_symm_apply g

theorem out_inc (g : G3 Z S.v) : S.out (S.inc g) = 1 := W.out_incl _ _

theorem cmp_out (x : W.X.A) : S.cmp (S.out x) = 1 := by
  change S.e (W.X.comp S.v _) = 1; rw [W.comp_out, map_one]

theorem inc_cmp_mul_out (x : W.X.A) : S.inc (S.cmp x) * S.out x = x := by
  change W.X.incl S.v (S.e.symm (S.e _)) * _ = x
  rw [MulEquiv.symm_apply_apply]; exact W.incl_mul_out _ _

theorem commute (g : G3 Z S.v) (x : W.X.A) : Commute (S.inc g) (S.out x) := W.commute_out _ _ _

theorem commute' {g : G3 Z S.v} {x : W.X.A} (h : W.X.comp S.v x = 1) : Commute (S.inc g) x :=
  W.api.commute _ _ _ h

theorem out_out (x : W.X.A) : S.out (S.out x) = S.out x := W.out_of_eq_one (W.comp_out _ _)

theorem mem_Cg_e {n : ℕ} {g : Z.Gv S.v} : S.e g ∈ Cg Z S.v n ↔ Z.InK S.v n g :=
  mem_Cg_iff.trans (S.M.mem_K n g)

theorem inK_symm {n : ℕ} {g : G3 Z S.v} : Z.InK S.v n (S.e.symm g) ↔ g ∈ Cg Z S.v n := by
  rw [← S.mem_Cg_e, MulEquiv.apply_symm_apply]

theorem cmp_mem {x : W.X.A} (hx : x ∈ W.K1) : S.cmp x ∈ Cg Z S.v 0 :=
  S.mem_Cg_e.2 (W.mem_K1.1 hx _)

theorem inc_mem {g : G3 Z S.v} : S.inc g ∈ W.K1 ↔ g ∈ Cg Z S.v 0 := W.incl_mem_K1.trans S.inK_symm

theorem cmp_gam (g : Z.Gamma) : S.cmp (W.X.θ (W.gam g)) = S.e (Z.toLoc S.v g) := by
  change S.e _ = _; rw [W.comp_gam]

/-- A lift of an element of `K_v`. -/
def liftL {g : G3 Z S.v} (hg : g ∈ Cg Z S.v 0) : W.Δ := W.lift ⟨S.inc g, S.inc_mem.2 hg⟩

theorem θ_liftL {g : G3 Z S.v} (hg : g ∈ Cg Z S.v 0) : W.X.θ (S.liftL hg) = S.inc g := W.θ_lift _

/-- The subgroup `K_v(m) · (K(n) outside v)`. -/
def Vk (m : ℕ) (n : Lev) : Subgroup W.X.A := (Cg Z S.v m).comap S.cmp ⊓ (W.K n).comap S.out

theorem mem_Vk {m : ℕ} {n : Lev} {x : W.X.A} :
    x ∈ S.Vk m n ↔ S.cmp x ∈ Cg Z S.v m ∧ S.out x ∈ W.K n := Iff.rfl

theorem Vk_le (m : ℕ) (n : Lev) : S.Vk m n ≤ W.K1 := fun x hx => by
  rw [← S.inc_cmp_mul_out x]
  exact mul_mem (S.inc_mem.2 (Cg_anti (Nat.zero_le _) hx.1)) (W.K_le n hx.2)

theorem conj_mem_Vk {m : ℕ} {n : Lev} {k h : W.X.A} (hk : k ∈ W.K1) (hh : h ∈ S.Vk m n) :
    k * h * k⁻¹ ∈ S.Vk m n := by
  rw [mem_Vk, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  exact ⟨conj_mem_Cg (S.cmp_mem hk) hh.1, W.conj_mem_K (W.out_mem_K hk _) hh.2⟩

theorem isOpen_Vk (m : ℕ) (n : Lev) : IsOpen (S.Vk m n : Set W.X.A) := by
  have hp : S.v.prime ^ m ≠ 0 := pow_ne_zero _ (prime_prime _).ne_zero
  let l : Lev := ⟨n.1 * S.v.prime ^ m, mul_ne_zero n.2 hp⟩
  refine Subgroup.isOpen_mono (H₁ := W.K l) (fun x hx => ⟨?_, W.K_anti (dvd_mul_right _ _)
    (W.out_mem_K hx _)⟩) (W.isOpen_K l)
  exact S.mem_Cg_e.2 ((inKn_pow m).1 (inKn_mono W.hO l.2 (dvd_mul_left _ _) (W.mem_K.1 hx _)))

/-- A cover of `K` by cosets of `K_v(m) · (K(n) outside v)`, from a fixed cover outside. -/
theorem exists_cover (n : Lev) : ∃ c₀ : ℕ, ∀ m, ∃ T : Finset W.X.A,
    T.card ≤ c₀ * (S.v.prime ^ m) ^ (Z.n * Z.n) ∧ (∀ c ∈ T, c ∈ W.K1) ∧
      ∀ x ∈ W.K1, ∃ c ∈ T, c⁻¹ * x ∈ S.Vk m n := by
  classical
  obtain ⟨T₀, h0, h0'⟩ := W.exists_cover_out S.v n
  refine ⟨T₀.card, fun m => ?_⟩
  obtain ⟨T, hT, h1, h1'⟩ := exists_cover_Cg (Z := Z) (v := S.v) m
  refine ⟨(T₀ ×ˢ T).image fun p => S.inc p.2 * p.1,
    Finset.card_image_le.trans (by rw [Finset.card_product]; gcongr), fun c hc => ?_,
    fun x hx => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_product] at hp
    exact mul_mem (S.inc_mem.2 (h1 _ hp.2)) (h0 _ hp.1).1
  · obtain ⟨c, hc, hc'⟩ := h0' x hx
    obtain ⟨b, hb, hb'⟩ := h1' _ (S.cmp_mem hx)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hc hb), ?_⟩
    have e1 : S.cmp c = 1 := by change S.e _ = 1; rw [(h0 c hc).2, map_one]
    rw [mem_Vk]
    simp only [map_mul, map_inv, cmp_inc, out_inc, e1, W.out_of_eq_one (h0 c hc).2, mul_one,
      one_mul]
    exact ⟨hb', hc'.1⟩

/-- The diagonal form of a good element, inside `θ⁻¹(K)`. -/
theorem exists_good {t : Z.Gamma} (ht : t ∈ S.d.Good S.v) :
    ∃ (s : Z.Gamma) (k : W.Δ) (τ σ : Tor Z S.v), Commute t s ∧ GPair S.d.k0 τ σ ∧
      S.cmp (W.X.θ (k⁻¹ * W.gam t * k)) = Tor.emb S.v τ ∧
      S.cmp (W.X.θ (k⁻¹ * W.gam s * k)) = Tor.emb S.v σ ∧
      S.out (W.X.θ (k⁻¹ * W.gam t * k)) = S.out (W.X.θ (W.gam t)) := by
  obtain ⟨s, k, τ, σ, hts, hk, hτ, hσ, h1, h2, h3⟩ := W.diag S.d S.v S.hv S.M t ht
  have hk' : rsl Z S.v k ∈ Cg Z S.v 0 := mem_Cg_iff.2 hk
  have mem : ∀ g : Z.Gamma, rsl Z S.v (k⁻¹ * S.M.e (Z.toLoc S.v g) * k) ∈ Cg Z S.v 0 := fun g => by
    rw [map_mul, map_mul, map_inv]
    have h := W.mem_K1.1 (W.gam g).2 S.v
    rw [W.comp_gam] at h
    exact conj_mem_Cg' hk' (S.mem_Cg_e.2 h)
  have dg' : ∀ {g : SLn Z.n (Kv S.v)} {d : Fin Z.n → Kv S.v}, IsDiag g d →
      IsDg (rsl Z S.v g) fun o => d ((rix Z).symm o) := fun {g d} h => by
    change Matrix.reindex _ _ (g : Mat Z.n (Kv S.v)) = _
    rw [h, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]; rfl
  obtain ⟨i, j, hij⟩ := h3
  refine ⟨s, S.liftL hk', Tor.mk' (dg' hτ) (mem t), Tor.mk' (dg' hσ) (mem s), hts,
    ⟨(S.d.adm _ S.hv).1, S.d.k0_pos, fun o => h1 _, fun o o' h => h2 _ _ ((rix Z).symm.injective.ne h),
      rix Z i, rix Z j, by
        change ¬ VDeep S.v 1 (σ ((rix Z).symm (rix Z i)) - σ ((rix Z).symm (rix Z j)))
        rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, θ_liftL, cmp_inc, cmp_gam,
    out_inc, Tor.emb_mk', inv_one, one_mul, mul_one, and_self, and_true]
  exact ⟨rfl, rfl⟩

theorem out_good {t : Z.Gamma} (ht : t ∈ S.d.Good S.v) {n : Lev} (hn : n.1 ∣ S.d.level) :
    S.out (W.X.θ (W.gam t)) ∈ W.Uo S.v n :=
  W.out_mem_Uo (W.K_anti hn (W.gam_mem_K ht))

end Site

end

end LayerPart.NA
