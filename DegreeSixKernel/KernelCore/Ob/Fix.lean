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
public import DegreeSixKernel.KernelCore.Ob.Quat
public import DegreeSixKernel.LayerExclusion.Ar.Gen
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! The front end of Orbits: fixed places and a deep model over each admissible cubic. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Ap KernelCore.MN KernelCore.AM KernelCore.DT CubicSupply.Ob CubicSupply.Sup

noncomputable section
/-! ## Cubics -/

theorem cong_le {m n : ℕ} {f g : Cub} (h : m ∣ n) (hc : f.Cong n g) : f.Cong m g :=
  have h' := Int.natCast_dvd_natCast.2 h
  ⟨h'.trans hc.1, h'.trans hc.2.1, h'.trans hc.2.2⟩

theorem exists_unscl {d n : ℕ} (hd : d ≠ 0) {f g : Cub}
    (h : f.Cong (d ^ 3 * n) (scl d g)) : ∃ u, f = scl d u ∧ u.Cong n g := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  simp only [scl] at ha hb hc
  push_cast at ha hb hc
  exact ⟨⟨g.a + d ^ 2 * (n * a), g.b + d * (n * b), g.c + n * c⟩,
    Cub.ext (by simp only [scl]; linear_combination ha) (by simp only [scl]; linear_combination hb)
      (by simp only [scl]; linear_combination hc),
    ⟨d ^ 2 * a, by simp only; ring⟩, ⟨d * b, by simp only; ring⟩, ⟨c, by simp only; ring⟩⟩

theorem ev_scl {R : Type*} [CommRing R] (d : ℕ) (g : Cub) (z : R) :
    ev (scl d g) (d * z) = d ^ 3 * ev g z := by
  simp only [ev, scl]; push_cast; ring

theorem noRoot_scl {d : ℕ} (hd : d ≠ 0) {g : Cub} (h : CubicSupply.Ar.NoRoot (-g.a) g.b (-g.c)) :
    CubicSupply.Ar.NoRoot (-(scl d g).a) (scl d g).b (-(scl d g).c) := by
  intro x hx
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
  refine h (x / d) ?_
  have hx' : ev (scl d g) x = 0 := (LayerExclusion.Ar.ev_eqA _ x).trans hx
  have := ev_scl d g (x / d)
  rw [mul_div_cancel₀ _ hd0, hx'] at this
  exact (LayerExclusion.Ar.ev_eqA _ _).symm.trans
    ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hd0))

theorem exists_unscl_root {L : Type} [Field L] [NumberField L] {d : ℕ} (hd : d ≠ 0) {g : Cub}
    {w : 𝓞 L} (hw : IsField L (scl d g) w) :
    ∃ u : 𝓞 L, (w : L) = d * u ∧ IsField L g u := by
  have hd0 : (d : L) ≠ 0 := Nat.cast_ne_zero.2 hd
  have h1 : ev (scl d g) (w : L) = 0 := by
    have := congrArg (algebraMap (𝓞 L) L) ((LayerExclusion.Ar.aeval_ev _ w).symm.trans hw.2)
    rwa [LayerExclusion.Ar.map_ev, map_zero] at this
  have e : (w : L) = d * ((w : L) / d) := (mul_div_cancel₀ _ hd0).symm
  have h2 := ev_scl d g ((w : L) / d)
  rw [← e, h1] at h2
  have h3 : ev g ((w : L) / d) = 0 := (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hd0)
  have h4 := (LayerExclusion.Ar.ev_eqA _ _).symm.trans h3
  exact ⟨⟨_, CubicSupply.Ar.isIntegral_of_cub h4⟩, e,
    LayerExclusion.Ar.isField_of hw.1 ((LayerExclusion.Ar.ev_eqA _ _).trans (CubicSupply.Ar.cub_of_coe h4))⟩

theorem irr_poly {f : Cub} (h : CubicSupply.Ar.NoRoot (-f.a) f.b (-f.c)) : Irreducible (f.poly ℚ) :=
  CubicSupply.Ar.poly_eq_pol f ▸ h.irreducible

theorem cf_cf {f : Cub} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
    (F : LayerExclusion.Ar.CF f L w) : Cf f L w := ⟨F.deg, F.nr, F.rt⟩

theorem inert_mono {m m' : ℕ} {g : Cub} (h : Inert m g) (hd : m' ∣ m) : Inert m' g :=
  fun p hp h' ↦ h p hp (h'.trans hd)

theorem inert_congr {m : ℕ} {f g : Cub} (h : Inert m g) (hc : f.Cong m g) : Inert m f :=
  fun p hp hd ↦ LayerExclusion.Ar.Irr.congr (h p hp hd) (cong_le hd hc)

theorem not_dvd_c {p : ℕ} {g : Cub} (h : LayerExclusion.Ar.Irr p g) : ¬ (p : ℤ) ∣ g.c := fun hc ↦
  h 0 (by simpa [ev] using hc)

theorem ev_map {Z : Setup} {f : Cub} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
    (F : LayerExclusion.Ar.CF f L w) (ψ : L →ₐ[ℚ] Z.D) : ev f (ψ w) = 0 := by
  rw [← LayerExclusion.Ar.map_ev, F.evL, map_zero]

/-! ## Transfer of depth -/

section Tr
variable {Z : Setup} {I : Invol Z} {L : Type} [Field L] [NumberField L] {S : Md}

theorem sm_rat (ψ : L →ₐ[ℚ] Z.D) {q : ℚ} (hq : Sm S.m 0 q) : (S.F Z).sm 0 (ψ q) := fun v hv ↦ by
  rw [← eq_ratCast (algebraMap ℚ L), AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  exact gd_smul0 (sm_modV.1 hq v hv) gd_one

/-- An embedding integral at `u` is integral on the local integers. -/
theorem sm_emb0 (hA : Arith) {g : Cub} {u : 𝓞 L} (hg : Inert S.m g) (hu : IsField L g u)
    {ψ : L →ₐ[ℚ] Z.D} (h : (S.F Z).sm 0 (ψ u)) {y : L} (hy : Sm S.m 0 y) :
    (S.F Z).sm 0 (ψ y) := by
  obtain ⟨x₀, x₁, x₂, h₀, h₁, h₂, rfl⟩ := hA.coord S g L u hg hu y hy
  simp only [lin3, map_add, map_mul, map_pow]
  exact (S.F Z).add ((S.F Z).add (sm_rat (S := S) ψ h₀) ((S.F Z).mulL (sm_rat (S := S) ψ h₁) h))
    ((S.F Z).mulL (sm_rat (S := S) ψ h₂) (by rw [pow_two]; exact (S.F Z).mulL h h))

theorem sm_emb {ψ : L →ₐ[ℚ] Z.D} (h : ∀ y, Sm S.m 0 y → (S.F Z).sm 0 (ψ y)) {k : ℕ} {y : L}
    (hy : Sm S.m k y) : (S.F Z).sm k (ψ y) := by
  have := (S.F Z).mulR ((S.F Z).π_pow k) (h _ ((sm_iff_div S.hm).1 hy))
  have e : (S.F Z).π ^ k * ψ (y / (S.m : L) ^ k) = ψ y := by
    change (S.m : Z.D) ^ _ * _ = _
    rw [← map_natCast ψ, ← map_pow, ← map_mul,
      mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 S.hm))]
  rwa [e] at this

theorem nr_eH {ψ : L →ₐ[ℚ] Z.D} (cs : ∀ y, Commute (ψ y) I.s)
    (h : ∀ y, Sm S.m 0 y → (S.F Z).sm 0 (ψ y)) {k : ℕ} {x y : L} (hxy : Nr2 S.m k x y) :
    (S.F Z).nr k (eH ψ cs ⟨x, y⟩) := by
  have e : eH ψ cs ⟨x, y⟩ - 1 = ψ (x - 1) + ψ y * I.s := by
    rw [eH_apply, map_sub, map_one]; abel
  rw [Flt.nr, e]
  exact (S.F Z).add (sm_emb h hxy.1) ((S.F Z).mulR (sm_emb h hxy.2) fun _ _ ↦ at_of_mem I.mem)

/-- The conjugate embedding. -/
theorem exists_moved {ψ : L →ₐ[ℚ] Z.D} (cs : ∀ y, Commute (ψ y) I.s) {X : Z.D} (hX : UnC I X) :
    ∃ ψ' : L →ₐ[ℚ] Z.D, (∀ y, ψ' y = X⁻¹ * ψ y * X) ∧ ∀ y, Commute (ψ' y) I.s := by
  have e : ∀ y, (cjD (inv_ne_zero hX.2)).comp ψ y = X⁻¹ * ψ y * X := fun y ↦ by
    rw [AlgHom.comp_apply, cjD_apply, inv_inv]
  exact ⟨_, e, fun y ↦ by
    rw [e]; exact (hX.1.inv_left₀.mul_left (cs y)).mul_left hX.1⟩

end Tr

/-! ## Abstract estimates -/

section Est
variable {D : Type} [DivisionRing D] (F : Flt D)

theorem sm_sq_sub {b k : ℕ} {J J₀ : D} (hb : F.sm 0 (F.π ^ b * J₀)) (h : F.sm (k + b) (J - J₀)) :
    F.sm k (J₀ * J₀ - J * J) := by
  have h' := F.neg h
  rw [neg_sub] at h'
  have e : J₀ * J₀ - J * J = J₀ * (J₀ - J) + (J₀ - J) * J₀ - (J - J₀) * (J - J₀) := by
    noncomm_ring
  rw [e]
  exact F.sub (F.add (F.bdL hb h') (F.bdR hb h'))
    (F.mulR (F.mono (Nat.le_add_right k b) h) (F.mono (Nat.zero_le _) h))

theorem sm_of_sub {θ θ₀ : D} (h : F.sm 0 (θ - θ₀)) (h₀ : F.sm 0 θ₀) : F.sm 0 θ := by
  simpa using F.add h h₀

theorem sm_trans3 {k : ℕ} {a b c d : D} (h1 : F.sm k (a - b)) (h2 : F.sm k (b - c))
    (h3 : F.sm k (c - d)) : F.sm k (a - d) := by
  have := F.add (F.add h1 h2) h3
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this

theorem nr_model {k : ℕ} {a j w : D} (ha : F.nr k a) (hj : F.sm k j) (hw : F.sm k w) :
    F.nr k (a + j) ∧ F.nr k (1 + w + w + (a * j + a * j)) := by
  have h1 := F.mulL (F.sm_of_nr ha) hj
  refine ⟨?_, ?_⟩
  · rw [Flt.nr, add_sub_right_comm]; exact F.add ha hj
  · rw [Flt.nr, show 1 + w + w + (a * j + a * j) - 1 = w + w + (a * j + a * j) by abel]
    exact F.add (F.add hw hw) (F.add h1 h1)

end Est

theorem t_abs {D : Type} [DivisionRing D] {s a a' j : D} (hs : s ≠ 0) (hja : j * a' = a * j)
    (h1 : s * (a' - j) = (a' + j) * s) (h : (a + j) * (a' - j) = 1) :
    (a + j) * s * (a + j)⁻¹ * s⁻¹ = a * a' + j * j + (a * j + a * j) := by
  rw [inv_eq_of_mul_eq_one_right h, mul_assoc (a + j), h1, ← mul_assoc,
    mul_inv_cancel_right₀ hs, add_mul, mul_add, mul_add, hja]; abel

theorem tOf_eq {Z : Setup} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
    (M : QMod I w) (hw : (w : L) ≠ 0) :
    I.tOf M.g = 1 + M.ψ w + M.ψ w + (M.a * M.j + M.a * M.j) := by
  have h : (M.a + M.j) * (M.a' - M.j) = 1 := by
    rw [← M.g_eq, ← M.g_inv, ← Ord.val_mul, mul_inv_cancel, Ord.val_one]
  have hja : M.j * M.a' = M.a * M.j := mul_right_cancel₀ (j_ne_of hw) (by
    rw [mul_assoc, ← M.j_a, ← mul_assoc, M.jsq, mul_assoc, M.jsq, (M.ca _).eq])
  have hc : M.a' * I.s = I.s * M.a' := mul_left_cancel₀ (j_ne_of hw) (by
    rw [← mul_assoc, hja, mul_assoc, M.j_s, mul_neg, ← mul_assoc, M.a_s.eq, mul_assoc, ← hja,
      ← mul_assoc, ← mul_assoc, M.j_s, neg_mul])
  rw [Invol.tOf, Ord.val_inv, M.g_eq, t_abs (s_ne I) hja
    (by rw [mul_sub, add_mul, M.j_s, hc]; abel) h, M.norm, M.jsq, map_add, map_one]

/-! ## One model -/

section One
variable {Z : Setup} (P : Placed Z) {S : Md}

theorem out_of (hS : P.S₀.V ⊆ S.V) : ∀ v ∉ S.V, 5 ≤ v.prime ∧ ¬ (v.prime : ℤ) ∣ P.I.r :=
  fun v hv ↦ P.out v fun h ↦ hv (hS h)

theorem hs_out (hI : IsoC) {L : Type} [Field L] [NumberField L] {f : Cub} {w : 𝓞 L}
    {ψ : L →ₐ[ℚ] Z.D} {j : Z.D} {β : Lˣ} (Q : QDat P.I f w ψ j β) (v : Pl L)
    (hv : ¬ Abv P.S₀.m v) : hs v (rU L P.I.r P.I.neg.ne) β = 1 := by
  have hv' : v.under (𝓞 ℚ) ∉ P.S₀.V := fun h ↦ hv ((abv_under (K := ℚ) v).1 (P.S₀.abv.2 h))
  exact hI.fin Z P.I _ L f w ψ j β Q v (fun h ↦ hv' (P.ram _ h)) (P.out _ hv').1 (P.out _ hv').2

theorem gen_hyp (hI : IsoC) {L : Type} [Field L] [NumberField L] {f : Cub} {w : 𝓞 L}
    {ψ : L →ₐ[ℚ] Z.D} {j : Z.D} {β : Lˣ} (Q : QDat P.I f w ψ j β) (F : LayerExclusion.Ar.CF f L w)
    (hf : Inert S.m f) (v : Pl L) (hv : Abv S.m v) :
    hs v (rU L P.I.r P.I.neg.ne) β = 1 ∨
      ∃ π : Lˣ, vl v (π : L) = WithZero.exp (-1) ∧ hs v (rU L P.I.r P.I.neg.ne) π = 1 := by
  by_cases h0 : Abv P.S₀.m v
  · obtain ⟨h1, h2⟩ := P.ramR _ (LayerExclusion.Ar.prm_prime v) (LayerExclusion.Ar.abvW.1 h0)
    refine Or.inr ⟨-rU L P.I.r P.I.neg.ne, ?_, (hs_eq_one _ _ _).2 ⟨0, 1, ?_⟩⟩
    · rw [Units.val_neg, Valuation.map_neg]
      exact (LayerExclusion.Ar.vl_exact h1 h2).trans
        (F.vl_prm (hf _ (LayerExclusion.Ar.prm_prime v) (LayerExclusion.Ar.abvW.1 hv)))
    · simp [rU]
  · exact Or.inl (hs_out P hI Q v h0)

/-- The data fixed for one set of places. -/
structure Ref (S : Md) (k : ℕ) where
  f₀ : Cub
  inert : Inert S.m f₀
  θ₀ : Z.D
  J₀ : Z.D
  θ₀_int : (S.F Z).sm 0 θ₀
  /-- The depth of the norms. -/
  n : ℕ
  n_ge : k + 1 ≤ n
  /-- The bound for `J₀`. -/
  b : ℕ
  bd : (S.F Z).sm 0 ((S.F Z).π ^ b * J₀)
  close : (S.F Z).sm n (θ₀ - J₀ * J₀)
  hs1 : ∀ (K : Type) [Field K] [NumberField K] (a c : Kˣ),
    Nr S.m n (c : K) → ∀ v : Pl K, Abv S.m v → hs v a c = 1
  adj : ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = 3 →
    ∀ d : L, Nr S.m n d → IsN (P.I.r : L) d →
    ∃ x y : L, d = x ^ 2 - P.I.r * y ^ 2 ∧ Nr2 S.m (k + 1) x y
  /-- The exponent of the congruence. -/
  N : ℕ
  near : ∀ (g : Cub) (θ : Z.D), g.Cong (S.m ^ N) f₀ → Commute θ P.I.s → ev g θ = 0 →
    ∃ X J : Z.D, UnC P.I X ∧ Dm S.V (n + b) (X⁻¹ * θ * X - θ₀) ∧
      AntiS P.I J ∧ Commute J (X⁻¹ * θ * X) ∧ Dm S.V (n + b) (J - J₀)

theorem nonempty_ref (hA : Arith) (hI : IsoC) (hN : NearC) (hO : OrderApi Z)
    (hS : P.S₀.V ⊆ S.V) (k : ℕ) : Nonempty (Ref P S k) := by
  obtain ⟨g, L, _, _, u, ψ, hg, hu, cs, hint⟩ := P.ref S hS
  have F := LayerExclusion.Ar.cf_of (LayerExclusion.Ar.noRoot_of S hg) hu
  obtain ⟨J₁, hJ₁, ha₁, cj₁⟩ := (eH_facts ψ cs F.deg).2
  obtain ⟨β₁, hβ₁⟩ := exists_sq_j ψ cs F.deg hJ₁ ha₁ cj₁
  have Q : QDat P.I g u ψ J₁ β₁ := ⟨irr_poly F.nr, hu, cs, cj₁, ha₁, hβ₁⟩
  obtain ⟨u₀, f₀, t, hu₀, hf₀, -, hgen⟩ :=
    hA.gen S P.I.r P.I.neg.ne P.I.neg g L u hg hu β₁ (gen_hyp P hI Q F hg)
  have F₀ := LayerExclusion.Ar.cf_of (LayerExclusion.Ar.noRoot_of S hf₀) hu₀
  obtain ⟨bH, hH⟩ := exists_hs_of_nr S
  obtain ⟨bA, hAd⟩ := hA.adj S P.I.r P.I.neg
  let n := k + 1 + bA + bH
  have hn : 0 < n := by omega
  obtain ⟨x, y, hxy⟩ := hgen n
  have hint' : ∀ y, Sm S.m 0 y → (S.F Z).sm 0 (ψ y) := fun y ↦ sm_emb0 hA hg hu hint
  let z : EE P.I L := ⟨x, y⟩
  have hsq := sq_eH (cs := cs) cj₁ ha₁ hβ₁ z
  have hu0 : (u₀ : L) ≠ 0 := by
    obtain ⟨v, hv⟩ := S.ex (K := L)
    exact LayerExclusion.Ar.coe_ne_zero_of_vl
      (F₀.vl_u (hf₀ _ (LayerExclusion.Ar.prm_prime v) (LayerExclusion.Ar.abvW.1 hv)))
  have hcl : (S.F Z).sm n (ψ u₀ - eH ψ cs z * J₁ * (eH ψ cs z * J₁)) := by
    have h1 : Sm S.m n (((x ^ 2 - P.I.r * y ^ 2) * β₁ / u₀ - 1) * u₀) :=
      Sm.mul_right hxy (sm_int u₀)
    rw [sub_mul, div_mul_cancel₀ _ hu0, one_mul] at h1
    have h2 := (S.F Z).neg (sm_emb hint' h1)
    rw [← map_neg, neg_sub, map_sub] at h2
    rwa [hsq, nmq_mk]
  have hJ₀ : eH ψ cs z * J₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hsq
    have h3 : nmq z * β₁ = 0 := ψ.toRingHom.injective (hsq.symm.trans (map_zero ψ).symm)
    rw [nmq_mk] at h3
    rw [h3, zero_div] at hxy
    exact nr_ne_zero hxy hn.ne' S.ex rfl
  obtain ⟨bN, hnear⟩ := hN hA Z hO P.I S f₀ (ψ u₀) _ hf₀ (cs _) (ev_map F₀ ψ)
    (hint' _ (sm_int u₀)) (anti_eH ha₁ z) (comm_eH cj₁ z _).symm hJ₀
  obtain ⟨b, hb⟩ := (S.F Z).bd (eH ψ cs z * J₁)
  exact ⟨⟨f₀, hf₀, ψ u₀, _, hint' _ (sm_int u₀), n, by omega, b, hb, hcl,
    fun K _ _ a c hc ↦ hH K a c (hc.mono (by omega)),
    fun L _ _ h3 d hd ↦ hAd L h3 (k + 1) d (hd.mono (by omega)),
    n + b + bN + 1, hnear (n + b)⟩⟩

variable {P} {k : ℕ}

/-- The scaling exponent. -/
abbrev Ref.e (R : Ref P S k) : ℕ := k + 1 + R.n + R.b

theorem nr_div_of {L : Type} [Field L] [NumberField L] {n : ℕ} {u β : L}
    (hu : ∀ v : Pl L, Abv S.m v → vl v u = 1) (h : Sm S.m (n + 1) (u - β)) :
    Nr S.m (n + 1) (u / β) := by
  have h1 : Nr S.m (n + 1) (β / u) := fun v hv ↦ by
    have hu0 := LayerExclusion.Ar.ne_zero_of_vl (hu v hv)
    rw [show β / u - 1 = -((u - β) / u) by field_simp; ring, Valuation.map_neg, map_div₀,
      hu v hv, div_one]
    exact h v hv
  simpa using h1.inv (Nat.succ_ne_zero n)

theorem hs_eq_of_div {L : Type} [Field L] [NumberField L] {v : Pl L} {a t u β : Lˣ}
    (h : hs v a (u / β) = 1) : hs v a (t ^ 2 * u) = hs v a β := by
  rw [hs_mul, LayerExclusion.Ar.hs_sq, one_mul, ← div_mul_cancel u β, hs_mul, h, one_mul]

theorem isN_of_scale {L : Type} [Field L] {a t u β : L} (ht : t ≠ 0)
    (h : IsN a (t ^ 2 * u / β)) : IsN a (u / β) := by
  have := h.div (isN_sq a t)
  rwa [mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)] at this

theorem nmq_ofq {I : Invol Z} {L : Type} [Field L] (x : L) :
    nmq (ofq x : EE I L) = x ^ 2 := by
  simp [nmq, ofq_re, ofq_im, pow_two]

section Two
variable {L : Type} [Field L] [NumberField L] (R : Ref P S k)

/-- The placed embedding. -/
theorem Ref.place (hA : Arith) (hS : P.S₀.V ⊆ S.V) {g : Cub} (hg : g.Cong (S.m ^ R.N) R.f₀)
    (hgi : Inert S.m g) {u : 𝓞 L} (hu : IsField L g u) :
    ∃ (ψ : L →ₐ[ℚ] Z.D) (J : Z.D) (β : Lˣ), QDat P.I g u ψ J β ∧
      (∀ y, Sm S.m 0 y → (S.F Z).sm 0 (ψ y)) ∧ (S.F Z).sm (R.n + R.b) (J - R.J₀) ∧
      Nr S.m R.n ((u : L) / β) ∧ (u : L) ≠ 0 := by
  have F := LayerExclusion.Ar.cf_of (LayerExclusion.Ar.noRoot_of S hgi) hu
  obtain ⟨ψ₀, cs₀⟩ := P.emb g L u (inert_mono hgi (Finset.prod_dvd_prod_of_subset _ _ _ hS)) hu
  obtain ⟨X, J, hX, hθ, hJ, hJu, hJJ⟩ := R.near g _ hg (cs₀ _) (ev_map F ψ₀)
  obtain ⟨ψ, hψ, cs⟩ := exists_moved cs₀ hX
  rw [← hψ] at hθ hJu
  have hθ' : (S.F Z).sm R.n (ψ u - R.θ₀) := (S.F Z).mono (Nat.le_add_right _ _) hθ
  have hint : ∀ y, Sm S.m 0 y → (S.F Z).sm 0 (ψ y) := fun y ↦
    sm_emb0 hA hgi hu (sm_of_sub _ ((S.F Z).mono (Nat.zero_le _) hθ') R.θ₀_int)
  have hdiff := sm_trans3 _ hθ' R.close (sm_sq_sub _ R.bd hJJ)
  have hvu : ∀ v : Pl L, Abv S.m v → vl v (u : L) = 1 := fun v hv ↦
    F.vl_u (hgi _ (LayerExclusion.Ar.prm_prime v) (LayerExclusion.Ar.abvW.1 hv))
  obtain ⟨n, hn⟩ : ∃ n, R.n = n + 1 := ⟨R.n - 1, by have := R.n_ge; omega⟩
  rw [hn] at hdiff
  obtain ⟨v₀, hv₀⟩ := S.ex (K := L)
  have hu0 : (u : L) ≠ 0 := LayerExclusion.Ar.coe_ne_zero_of_vl (hvu v₀ hv₀)
  have hJ0 : J ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, sub_zero] at hdiff
    have h1 := sm_of_dm ψ hdiff v₀ hv₀
    rw [hvu v₀ hv₀] at h1
    exact (pow_lt_one' hv₀ (Nat.succ_ne_zero n)).not_ge h1
  have cj := (cf_cf F).comm ψ hJu.symm
  obtain ⟨β, hβ⟩ := exists_sq_j ψ cs F.deg hJ0 hJ cj
  rw [hβ, ← map_sub] at hdiff
  exact ⟨ψ, J, β, ⟨irr_poly F.nr, hu, cs, cj, hJ, hβ⟩, hint, hJJ,
    hn ▸ nr_div_of hvu (sm_of_dm ψ hdiff), hu0⟩

theorem Ref.sm_j {J E : Z.D} (hJ : (S.F Z).sm (R.n + R.b) (J - R.J₀)) (hE : (S.F Z).nr (k + 1) E) :
    (S.F Z).sm (k + 1) ((S.m : Z.D) ^ R.e * E * J) := by
  have h2 := (S.F Z).sm_scale (k := k + 1) ((S.F Z).bd_mono R.bd
    (show R.b ≤ R.n + R.b from Nat.le_add_left _ _))
  rw [← add_assoc] at h2
  have h3 : (S.F Z).sm (k + 1) ((S.F Z).π ^ R.e * (J - R.J₀)) :=
    (S.F Z).mulR ((S.F Z).mono (by simp only [Ref.e]; omega) ((S.F Z).π_pow R.e))
      ((S.F Z).mono (Nat.zero_le _) hJ)
  have h1 := (S.F Z).add h3 h2
  rw [← mul_add, sub_add_cancel] at h1
  have h4 := (S.F Z).mulL ((S.F Z).sm_of_nr hE) h1
  have e : (S.m : Z.D) ^ R.e * E * J = E * ((S.F Z).π ^ R.e * J) := by
    rw [((Nat.cast_commute S.m E).pow_left R.e).eq, mul_assoc]; rfl
  rwa [e]

theorem Ref.norms (hA : Arith) (hI : IsoC) (hS : P.S₀.V ⊆ S.V) {g f : Cub} {u w : 𝓞 L}
    {ψ : L →ₐ[ℚ] Z.D} {J : Z.D} {β : Lˣ} (Q : QDat P.I g u ψ J β)
    (hdiv : Nr S.m R.n ((u : L) / β)) (hf : Irreducible (f.poly ℚ)) (hw : IsField L f w)
    (hadm : Adm P.I S.m f) (t u' h' : Lˣ) (hu' : (u' : L) = u)
    (hwt : ((t ^ 2 * u' : Lˣ) : L) = w) (hh' : (h' : L) = 1 + w) (hnh : Nr S.m R.n (h' : L)) :
    IsN (P.I.r : L) (1 + w) ∧ IsN (P.I.r : L) ((u : L) / β) := by
  obtain ⟨N1, N2⟩ := hA.glob Z P.I P.I.neg.ne S (out_of P hS) f L w hf hw hadm
    (t ^ 2 * u') h' β hwt hh' (hI.real Z P.I L g u ψ J β Q)
    (fun v hv ↦ ⟨R.hs1 L _ _ hnh v hv, hs_eq_of_div (R.hs1 L _ (u' / β)
      (by rw [Units.val_div_eq_div_val, hu']; exact hdiv) v hv)⟩)
    fun v hv ↦ hs_out P hI Q v fun h0 ↦
      hv ((abv_under (K := ℚ) v).1 (S.abv.2 (hS (P.S₀.abv.1 ((abv_under (K := ℚ) v).2 h0)))))
  rw [hh'] at N1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, hu'] at N2
  exact ⟨N1, isN_of_scale t.ne_zero N2⟩

end Two

theorem Ref.make (hA : Arith) (hI : IsoC) (hS : P.S₀.V ⊆ S.V) (R : Ref P S k) (g : Cub)
    (hg : g.Cong (S.m ^ R.N) R.f₀) (hg1 : g.Cong S.m R.f₀)
    (hadm : Adm P.I S.m (scl (S.m ^ (R.e + R.e)) g))
    (L : Type) [Field L] [NumberField L] (w : 𝓞 L)
    (hw : IsField L (scl (S.m ^ (R.e + R.e)) g) w) :
    ∃ M : QMod P.I w, ∀ v ∈ S.V, GD v k (val M.g - 1) ∧ GD v k (P.I.tOf M.g - 1) ∧
      ∀ y : 𝓞 L, At v (M.ψ y) := by
  have hd : S.m ^ (R.e + R.e) ≠ 0 := pow_ne_zero _ S.hm
  obtain ⟨u, hwu, hu⟩ := exists_unscl_root hd hw
  rw [Nat.cast_pow] at hwu
  have hgi : Inert S.m g := inert_congr R.inert hg1
  obtain ⟨ψ, J, β, Q, hint, hJJ, hdiv, hu0⟩ := R.place hA hS hg hgi hu
  have hsw : Sm S.m R.n (w : L) := by
    rw [hwu]
    exact ((sm_pow_self S.m _).mul_right (sm_int u)).mono (by simp only [Ref.e]; omega)
  have hnh : Nr S.m R.n (1 + (w : L)) := (S.FK L).nr_add hsw
  have hn0 : R.n ≠ 0 := by have := R.n_ge; omega
  let t : Lˣ := Units.mk0 ((S.m : L) ^ R.e) (pow_ne_zero _ (Nat.cast_ne_zero.2 S.hm))
  let u' : Lˣ := Units.mk0 _ hu0
  let h' : Lˣ := Units.mk0 _ (nr_ne_zero hnh hn0 S.ex)
  have hwt' : (t : L) ^ 2 * u = w := by
    rw [hwu, pow_add, pow_two]; rfl
  have hwt : ((t ^ 2 * u' : Lˣ) : L) = w := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]; exact hwt'
  have hw0 : (w : L) ≠ 0 := hwt ▸ (t ^ 2 * u').ne_zero
  have Fw : LayerExclusion.Ar.CF (scl (S.m ^ (R.e + R.e)) g) L w :=
    LayerExclusion.Ar.cf_of (noRoot_scl hd (LayerExclusion.Ar.noRoot_of S hgi)) hw
  obtain ⟨N1, N3⟩ := R.norms hA hI hS Q hdiv (irr_poly Fw.nr) hw hadm t u' h' rfl hwt rfl hnh
  obtain ⟨x, y, hxy, hA1⟩ := R.adj L hw.1 _ hnh N1
  obtain ⟨x', y', hxy', hE1⟩ := R.adj L hw.1 _ hdiv N3
  let E : EE P.I L := ofq (t : L) * ⟨x', y'⟩
  have hjj : eH ψ Q.cs E * J * (eH ψ Q.cs E * J) = ψ w := by
    rw [sq_eH Q.cj Q.anti Q.sq, nmq_mul, nmq_mk x' y', ← hxy', nmq_ofq, mul_assoc,
      div_mul_cancel₀ _ β.ne_zero, hwt']
  obtain ⟨M, hMψ, hMa, hMj⟩ := exists_qmod ψ Q.cs (cf_cf Fw) hw0 h'.ne_zero
    (anti_eH Q.anti E) (comm_eH Q.cj E) hjj (A := ⟨x, y⟩) ((nmq_mk x y).trans hxy.symm)
  have hsj : (S.F Z).sm (k + 1) M.j := by
    have := R.sm_j hJJ (nr_eH Q.cs hint hE1)
    rw [hMj, map_mul, eH_of]
    change (S.F Z).sm _ (ψ ((S.m : L) ^ R.e) * _ * _)
    rwa [map_pow, map_natCast]
  obtain ⟨h5, h6⟩ := nr_model (S.F Z) (nr_eH Q.cs hint hA1) hsj
    ((S.F Z).mono R.n_ge (sm_emb hint hsw))
  refine ⟨M, fun v hv ↦ ⟨?_, ?_, fun y ↦ ?_⟩⟩
  · rw [M.g_eq, hMa]; exact (S.F Z).mono (Nat.le_succ k) h5 v hv
  · rw [tOf_eq M hw0, hMa, hMψ]; exact (S.F Z).mono (Nat.le_succ k) h6 v hv
  · rw [hMψ]; exact hint _ (sm_int y) v hv

end One

/-- **The front end.** -/
theorem front_of (hA : Arith) (hI : IsoC) (hB : BaseC) (hP : PlaceC) (hN : NearC) : FrontC := by
  classical
  intro Z hO
  obtain ⟨P⟩ := hP hA hB Z hO
  refine ⟨P.I, fun B k ↦ ?_⟩
  let S : Md := ⟨P.S₀.V ∪ B, P.S₀.ne.mono Finset.subset_union_left⟩
  have hS : P.S₀.V ⊆ S.V := Finset.subset_union_left
  obtain ⟨R⟩ := nonempty_ref P hA hI hN hO hS k
  have hirr : ∀ v ∈ S.V, LayerExclusion.Ar.Irr v.prime R.f₀ := fun v hv ↦
    R.inert _ (prime_prime v) (dvd_modV.2 hv)
  have hK : S.m ^ (3 * (R.e + R.e) + (R.N + 1)) = (S.m ^ (R.e + R.e)) ^ 3 * S.m ^ (R.N + 1) := by
    rw [← pow_mul, mul_comm _ 3, pow_add]
  refine ⟨⟨S.V, Finset.subset_union_right, S.ne, fun v hv ↦ ⟨(out_of P hS v hv).1,
    (out_of P hS v hv).2, fun h ↦ hv (hS (P.ram v h))⟩, R.e + R.e, by simp only [Ref.e]; omega,
    R.f₀, fun v hv x ↦ ?_, fun v hv ↦ not_dvd_c (hirr v hv), 3 * (R.e + R.e) + (R.N + 1),
    by omega, fun f hf hadm L _ _ w hw ↦ ?_⟩⟩
  · have : NeZero v.prime := ⟨(prime_prime v).ne_zero⟩
    exact (hirr v hv).ne x
  · rw [hK] at hf
    obtain ⟨g, rfl, hg⟩ := exists_unscl (pow_ne_zero _ S.hm) hf
    exact R.make hA hI hS g (cong_le (pow_dvd_pow _ (Nat.le_succ _)) hg)
      (cong_le (dvd_pow_self _ (Nat.succ_ne_zero _)) hg) hadm L w hw

end

end KernelCore.Ob
end
