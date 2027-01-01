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

public import TernaryKernel.Layers.Frame
public import TernaryKernel.Layers.GroupApi
public import TernaryKernel.Layers.Endgame

/-!
# Shared infrastructure for the exclusion of layers
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel CoreLib Filter Topology

noncomputable section

/-! ## The endgame -/

/-- A supply of good elements contradicts a family of windows. -/
theorem false_of_windows {Z : Setup} (hsup : Supply Z) (d : Datum Z)
    (h : Windows d.v.prime Z.c d.Good) : False := by
  refine h.false (prime_prime d.v).two_le fun C D e => ?_
  filter_upwards [hsup d C D e] with T ⟨lv, _, h1, h2⟩
  exact ⟨lv, h1, h2⟩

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

theorem card_le_mul_of_cover {Δ Q : Type} [Group Δ] [Group Q] (f : Δ →* Q)
    (hf : Function.Surjective f) (B : Subgroup Q) {ι : Type} [Finite ι] (c : ι → Δ)
    (h : ∀ x, ∃ i, f ((c i)⁻¹ * x) ∈ B) : Nat.card Q ≤ Nat.card ι * Nat.card B := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup B]
  refine Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective
    (fun i => ((f (c i) : Q) : Q ⧸ B)) fun q => ?_)
  induction q using QuotientGroup.induction_on with
  | H q =>
    obtain ⟨x, rfl⟩ := hf q
    obtain ⟨i, hi⟩ := h x
    rw [map_mul, map_inv] at hi
    exact ⟨i, QuotientGroup.eq.2 hi⟩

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
  rw [Setup.InKn, show (v.prime ^ k).factorization v.prime = k from levPow_fac v k]

theorem not_dvd_pow_of_ne {v w : Place} (h : w ≠ v) (k : ℕ) : ¬ w.prime ∣ v.prime ^ k := fun hd =>
  h (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1
      ((prime_prime w).dvd_of_dvd_pow hd))))

theorem inK_one (v : Place) (k : ℕ) : Z.InK v k 1 := by
  refine inK_iff.2 fun i j => ?_
  rw [lval_one, sub_self]; exact QDp.zero k

/-- Choose a datum inside an infinite set of admissible places, avoiding the divisors of
`mfix`. -/
theorem exists_datum (hO : OrderApi Z) {S : Set Place} (hS : S.Infinite)
    (hadm : ∀ v ∈ S, Z.Adm v) {mfix : ℕ} (hm : mfix ≠ 0) :
    ∃ d : Datum Z, d.mfix = mfix ∧ d.v ∈ S := by
  obtain ⟨v, hv, hv'⟩ := (hS.diff (placesOf mfix).finite_toSet).nonempty
  exact ⟨⟨v, 1, mfix, hadm v hv, (hO.model v (hadm v hv)).some, le_rfl, hm,
    fun hd => hv' ((mem_placesOf hm).2 hd)⟩, rfl, hv⟩

/-- The same datum with another level. -/
def relevel (d : Datum Z) {m : ℕ} (hm : m ≠ 0) : Datum Z :=
  { d with
    mfix := m / d.v.prime ^ m.factorization d.v.prime
    mfix_pos := (Nat.ordCompl_pos _ hm).ne'
    coprime := Nat.not_dvd_ordCompl (prime_prime _) hm }

theorem noFiniteIndex_Gv (hO : OrderApi Z) {v : Place} (hv : Z.Adm v) :
    ∀ H : Subgroup (Z.Gv v), H.FiniteIndex → H = ⊤ := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective
  obtain ⟨M⟩ := hO.model v hv
  intro H hH
  have := hH
  rw [← Subgroup.map_comap_eq_self_of_surjective (f := M.e.symm.toMonoidHom) M.e.symm.surjective H,
    eq_top_of_finiteIndex (H.comap M.e.symm.toMonoidHom),
    Subgroup.map_top_of_surjective _ M.e.symm.surjective]

/-! ## The context -/

/-- A completion with the hypotheses available for excluding layers. -/
structure Ctx (Z : Setup) where
  X : Completion Z
  hO : OrderApi Z
  api : X.Api
  nocentral : NoCentral Z
  moving : Moving Z
  supply : Supply Z

def Ctx.mk' (h : Contract.LayerBase Z) (X : Completion Z) : Ctx Z :=
  ⟨X, h.1.1, (h.1.2.2.2 X).2, h.2.1, h.2.2.1, h.2.2.2⟩

namespace Ctx

variable {Z : Setup} (W : Ctx Z)

/-- `K(n)`. -/
def K (n : Lev) : Subgroup W.X.A := (toExt W.hO W.X).K n

/-- `K`. -/
abbrev K1 : Subgroup W.X.A := W.K lev1

/-- `θ⁻¹(K)`. -/
abbrev Δ : Subgroup W.X.E := W.K1.comap W.X.θ

theorem mem_K {n : Lev} {x : W.X.A} : x ∈ W.K n ↔ ∀ v, Z.InKn v n.1 (W.X.comp v x) :=
  mem_box_iff (hO := W.hO) (c := W.X.comp)

theorem mem_K1 {x : W.X.A} : x ∈ W.K1 ↔ ∀ v, Z.InK v 0 (W.X.comp v x) :=
  W.mem_K.trans (forall_congr' fun _ => inKn_one)

theorem mem_Δ {e : W.X.E} : e ∈ W.Δ ↔ W.X.θ e ∈ W.K1 := Iff.rfl

theorem K_le (n : Lev) : W.K n ≤ W.K1 := Abs.Sys.box_le_one n

theorem conj_mem_K {n : Lev} {k h : W.X.A} (hk : k ∈ W.K1) (hh : h ∈ W.K n) :
    k * h * k⁻¹ ∈ W.K n := Abs.Sys.conj_mem_box hk hh

theorem conj_mem_K' {n : Lev} {k h : W.X.A} (hk : k ∈ W.K1) (hh : h ∈ W.K n) :
    k⁻¹ * h * k ∈ W.K n := by simpa using W.conj_mem_K (inv_mem hk) hh

theorem isOpen_K (n : Lev) : IsOpen (W.K n : Set W.X.A) := (toExt W.hO W.X).isOpen_K n

theorem isOpen_Δ : IsOpen (W.Δ : Set W.X.E) := (toExt W.hO W.X).isOpen_Khat lev1

theorem isCompact_Δ : IsCompact (W.Δ : Set W.X.E) := (toExt W.hO W.X).compact

instance : CompactSpace W.Δ := isCompact_iff_compactSpace.1 W.isCompact_Δ

instance : CompactSpace W.X.C := isCompact_iff_compactSpace.1 W.api.compact_C

theorem exists_K_sub {U : Set W.X.A} (hU : U ∈ 𝓝 (1 : W.X.A)) :
    ∃ n : Lev, (W.K n : Set W.X.A) ⊆ U := ((toExt W.hO W.X).basisA U).1 hU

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
    (mem_Kn_iff W.hO (n := lev1)).1 ((W.api.mem_gamma g).1 g.2)

theorem coe_gam (g : Z.Gamma) : (W.gam g : W.X.E) = W.X.ι g := rfl

theorem comp_gam (g : Z.Gamma) (v : Place) : W.X.comp v (W.X.θ (W.gam g)) = Z.toLoc v g :=
  W.X.θ_ι g v

theorem C_le_Δ : W.X.C ≤ W.Δ := (toExt W.hO W.X).C_le_Khat lev1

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
    W.api.dense ((mem_Kn_iff W.hO (n := lev1)).2 e.2)
  obtain ⟨_, hc, g, rfl⟩ := mem_closure_iff_nhds.1 hd _ (Abs.coset_mem_nhds hU (e : W.X.E))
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
  W.incl_mem_K.trans inKn_one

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

/-- A neighbourhood of `1` contains some `K_v(a)` and `K(n)` outside `v`. -/
theorem exists_split {v : Place} {U : Set W.X.A} (hU : U ∈ 𝓝 (1 : W.X.A)) :
    ∃ (a : ℕ) (n : Lev), ¬ v.prime ∣ n.1 ∧
      (∀ g, Z.InK v a g → W.X.incl v g ∈ U) ∧ (W.Uo v n : Set W.X.A) ⊆ U := by
  obtain ⟨n, hn⟩ := W.exists_K_sub hU
  have hnd := Nat.not_dvd_ordCompl (prime_prime v) n.2
  refine ⟨n.1.factorization v.prime, ⟨_, (Nat.ordCompl_pos v.prime n.2).ne'⟩, hnd,
    fun g hg => hn (W.incl_mem_K.2 hg), fun x hx => hn (W.mem_K.2 fun w => ?_)⟩
  by_cases h : w = v
  · subst h; rw [(W.mem_Uo.1 hx).2]; exact inK_one _ _
  · have := W.mem_K.1 (W.mem_Uo.1 hx).1 w
    have hne : w.prime ≠ v.prime := fun e => not_dvd_pow_of_ne h 1 (by rw [e, pow_one])
    rwa [Setup.InKn, Nat.factorization_ordCompl, Finsupp.erase_ne hne] at this

/-- A cover of `K` outside `v` by cosets of `K(n)`. -/
theorem exists_cover_out (v : Place) (n : Lev) :
    ∃ T : Finset W.X.A, (∀ c ∈ T, c ∈ W.Uo v lev1) ∧
      ∀ x ∈ W.K1, ∃ c ∈ T, c⁻¹ * W.out v x ∈ W.Uo v n := by
  classical
  obtain ⟨T, hT⟩ := Abs.exists_finite_cover W.isCompact_Δ ((toExt W.hO W.X).isOpen_Khat n)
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

/-- Choose a datum at a moving place. -/
theorem exists_datum' {N : Subgroup W.X.E} (hN : W.X.IsLayer N) (hc : ¬ W.X.Central N)
    {mfix : ℕ} (hm : mfix ≠ 0) : ∃ d : Datum Z, d.mfix = mfix ∧ ¬ W.X.InZ N d.v := by
  obtain ⟨d, h1, h2⟩ := exists_datum W.hO (W.moving W.X N hN hc) (fun v hv => hv.1) hm
  exact ⟨d, h1, h2.2⟩

end Ctx

/-! ## The context at one place -/

/-- The place of a datum, read in coordinates where `c = sw`. -/
structure Site {Z : Setup} (W : Ctx Z) where
  d : Datum Z

def Ctx.site {Z : Setup} (W : Ctx Z) (d : Datum Z) : Site W := ⟨d⟩

namespace Site

variable {Z : Setup} {W : Ctx Z} (S : Site W)

/-- The place. -/
abbrev v : Place := S.d.v

/-- The model in coordinates where `c = sw`. -/
def e : Z.Gv S.v ≃* G3 S.v := S.d.M.e.trans (MulAut.conj (frm S.v)⁻¹)

theorem e_apply (g : Z.Gv S.v) : S.e g = (frm S.v)⁻¹ * S.d.M.e g * frm S.v := by
  change (frm S.v)⁻¹ * S.d.M.e g * (frm S.v)⁻¹⁻¹ = _; rw [inv_inv]

/-- `SL₃(ℚ_v) → G(𝔸_f)`. -/
def inc : G3 S.v →* W.X.A := (W.X.incl S.v).comp S.e.symm.toMonoidHom

/-- `G(𝔸_f) → SL₃(ℚ_v)`. -/
def cmp : W.X.A →* G3 S.v := S.e.toMonoidHom.comp (W.X.comp S.v)

/-- The part outside `v`. -/
abbrev out : W.X.A →* W.X.A := W.out S.v

theorem cmp_inc (g : G3 S.v) : S.cmp (S.inc g) = g := by
  change S.e (W.X.comp S.v (W.X.incl S.v _)) = g
  rw [W.X.comp_incl]; exact S.e.apply_symm_apply g

theorem out_inc (g : G3 S.v) : S.out (S.inc g) = 1 := W.out_incl _ _

theorem cmp_out (x : W.X.A) : S.cmp (S.out x) = 1 := by
  change S.e (W.X.comp S.v _) = 1; rw [W.comp_out, map_one]

theorem inc_cmp_mul_out (x : W.X.A) : S.inc (S.cmp x) * S.out x = x := by
  change W.X.incl S.v (S.e.symm (S.e _)) * _ = x
  rw [MulEquiv.symm_apply_apply]; exact W.incl_mul_out _ _

theorem commute (g : G3 S.v) (x : W.X.A) : Commute (S.inc g) (S.out x) := W.commute_out _ _ _

theorem commute' {g : G3 S.v} {x : W.X.A} (h : W.X.comp S.v x = 1) : Commute (S.inc g) x :=
  W.api.commute _ _ _ h

theorem out_out (x : W.X.A) : S.out (S.out x) = S.out x := W.out_of_eq_one (W.comp_out _ _)

theorem mem_Cg_e {n : ℕ} {g : Z.Gv S.v} : S.e g ∈ Cg S.v n ↔ Z.InK S.v n g := by
  have hf := frm_mem (adm_ne_two S.d.adm)
  rw [← S.d.M.mem_K n g, e_apply]
  refine Iff.trans ⟨fun h => ?_, conj_mem_Cg' hf⟩ mem_Cg_iff
  have := conj_mem_Cg hf h
  rwa [show ∀ a b : G3 S.v, a * (a⁻¹ * b * a) * a⁻¹ = b from fun a b => by group] at this
theorem inK_symm {n : ℕ} {g : G3 S.v} : Z.InK S.v n (S.e.symm g) ↔ g ∈ Cg S.v n := by
  rw [← S.mem_Cg_e, MulEquiv.apply_symm_apply]

theorem cmp_mem {x : W.X.A} (hx : x ∈ W.K1) : S.cmp x ∈ Cg S.v 0 :=
  S.mem_Cg_e.2 (W.mem_K1.1 hx _)

theorem inc_mem {g : G3 S.v} : S.inc g ∈ W.K1 ↔ g ∈ Cg S.v 0 := W.incl_mem_K1.trans S.inK_symm

theorem cmp_gam (g : Z.Gamma) : S.cmp (W.X.θ (W.gam g)) = S.e (Z.toLoc S.v g) := by
  change S.e _ = _; rw [W.comp_gam]

/-- A lift of an element of `K_v`. -/
def liftL {g : G3 S.v} (hg : g ∈ Cg S.v 0) : W.Δ := W.lift ⟨S.inc g, S.inc_mem.2 hg⟩

theorem θ_liftL {g : G3 S.v} (hg : g ∈ Cg S.v 0) : W.X.θ (S.liftL hg) = S.inc g := W.θ_lift _

theorem exists_split {U : Set W.X.A} (hU : U ∈ 𝓝 (1 : W.X.A)) :
    ∃ (a : ℕ) (n : Lev), ¬ S.v.prime ∣ n.1 ∧
      (∀ g ∈ Cg S.v a, S.inc g ∈ U) ∧ (W.Uo S.v n : Set W.X.A) ⊆ U := by
  obtain ⟨a, n, h1, h2, h3⟩ := W.exists_split (v := S.v) hU
  exact ⟨a, n, h1, fun g hg => h2 _ (S.inK_symm.2 hg), h3⟩

/-- The subgroup `K_v(m) · (K(n) outside v)`. -/
def Vk (m : ℕ) (n : Lev) : Subgroup W.X.A := (Cg S.v m).comap S.cmp ⊓ (W.K n).comap S.out

theorem mem_Vk {m : ℕ} {n : Lev} {x : W.X.A} :
    x ∈ S.Vk m n ↔ S.cmp x ∈ Cg S.v m ∧ S.out x ∈ W.K n := Iff.rfl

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
    T.card ≤ c₀ * (S.v.prime ^ m) ^ 9 ∧ (∀ c ∈ T, c ∈ W.K1) ∧
      ∀ x ∈ W.K1, ∃ c ∈ T, c⁻¹ * x ∈ S.Vk m n := by
  classical
  obtain ⟨T₀, h0, h0'⟩ := W.exists_cover_out S.v n
  refine ⟨T₀.card, fun m => ?_⟩
  obtain ⟨T, hT, h1, h1'⟩ := exists_cover_Cg (v := S.v) m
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

theorem cmp_c : S.cmp (W.X.θ (W.gam Z.c)) = sw := by
  rw [cmp_gam, e_apply]; exact frm_conj _ S.d.adm.1.1

/-- The diagonal form of a good element, inside `θ⁻¹(K)`. -/
theorem exists_good {lv : ℕ} {g : Z.Gamma} (hg : g ∈ S.d.Good lv) :
    ∃ (s : Z.Gamma) (k : W.Δ) (τ σ : Tor S.v), Commute (cm g Z.c) s ∧ GPair S.d.k0 lv τ σ ∧
      S.cmp (W.X.θ (k⁻¹ * W.gam (cm g Z.c) * k)) = Tor.emb S.v τ ∧
      S.cmp (W.X.θ (k⁻¹ * W.gam s * k)) = Tor.emb S.v σ ∧
      S.cmp (W.X.θ (k⁻¹ * W.gam Z.c * k)) = sw ∧
      S.out (W.X.θ (k⁻¹ * W.gam (cm g Z.c) * k)) = S.out (W.X.θ (W.gam (cm g Z.c))) := by
  obtain ⟨-, s, k, l, a, b, hts, hk, hc, ht, h1, h2, hs, h3, h4⟩ := hg
  have hv2 := adm_ne_two S.d.adm
  have hk0 : k ∈ Cg S.v 0 := mem_Cg_iff.2 hk
  let K : G3 S.v := (frm S.v)⁻¹ * k * rev3
  have hK : K ∈ Cg S.v 0 := mul_mem (mul_mem (inv_mem (frm_mem hv2)) hk0) rev3_mem
  have eK : ∀ x : Z.Gamma, K⁻¹ * S.e (Z.toLoc S.v x) * K = rev3⁻¹ * (k⁻¹ * S.d.img x * k) * rev3 :=
    fun x => by rw [e_apply]; simp only [K, Datum.img]; group
  have mem : ∀ x : Z.Gamma, rev3⁻¹ * (k⁻¹ * S.d.img x * k) * rev3 ∈ Cg S.v 0 := fun x => by
    rw [← eK]; exact conj_mem_Cg' hK (S.cmp_gam x ▸ S.cmp_mem (W.gam x).2)
  have ht' := rev3_diag ht
  have hs' := rev3_diag hs
  refine ⟨s, S.liftL hK, Tor.mk' ht' (mem _), Tor.mk' hs' (mem _), hts,
    gpair_of hv2 S.d.k0_pos ht' hs' _ _ (Dp.vdeep.2 h1) (fun h => h2 ?_) (Dp.vdeep.2 h3)
      (fun h => h4 (Dp.vdeep.1 h)), ?_⟩
  · have := Dp.vdeep.1 h; exact_mod_cast this
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, θ_liftL, cmp_inc, cmp_gam,
    out_inc, Tor.emb_mk', inv_one, one_mul, mul_one, eK]
  exact ⟨rfl, trivial, rev3_sw hc, trivial⟩

theorem out_good {lv : ℕ} {g : Z.Gamma} (hg : g ∈ S.d.Good lv) {n : Lev}
    (hn : ∀ w, w ≠ S.v → n.1.factorization w.prime ≤ S.d.mfix.factorization w.prime) :
    S.out (W.X.θ (W.gam (cm g Z.c))) ∈ W.Uo S.v n := by
  refine ⟨W.mem_K.2 fun w => ?_, W.comp_out _ _⟩
  by_cases h : w = S.v
  · subst h; rw [W.comp_out]; exact inK_one _ _
  · rw [W.comp_out_ne h, W.comp_gam]
    exact W.hO.anti w _ _ _ (hn w h) (hg.1 w h)

end Site

theorem fac_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) (p : ℕ) :
    m.factorization p ≤ n.factorization p :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn h) hn).2 h p

theorem fac_relevel (d : Datum Z) {m : ℕ} (hm : m ≠ 0) {w : Place} (hw : w ≠ d.v) :
    (relevel d hm).mfix.factorization w.prime = m.factorization w.prime := by
  have hne : w.prime ≠ d.v.prime := fun e => not_dvd_pow_of_ne hw 1 (by rw [e, pow_one])
  change (m / _).factorization _ = _
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hne]

end

end LayerLib
