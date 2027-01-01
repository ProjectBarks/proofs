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

public import CubicKernel.Base
public import CubicKernel.Orbits.Field

@[expose] public section

/-! # The orbit count -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.OR

open CubicKernel.Defs CubicKernel.Core CubicKernel.Arith NumberField Polynomial Module

noncomputable section

variable {Z : Setup}

/-- The element of `Γ` with underlying element `x`. -/
def mkGam (x : Z.D) (h : nrdQ x = 1) (hx : x ∈ Z.O) : Z.Gamma :=
  ⟨mkG x h, (mem_gamma' _).2 hx⟩

@[simp] theorem elt_mkGam (x : Z.D) (h : nrdQ x = 1) (hx : x ∈ Z.O) : Z.elt (mkGam x h hx) = x :=
  rfl

theorem intCast_mem_O (i : ℤ) : (i : Z.D) ∈ Z.O := (toSubalg (ord Z)).intCast_mem i

theorem natCast_mul_mem_O (n : ℕ) {x : Z.D} (hx : x ∈ Z.O) : (n : Z.D) * x ∈ Z.O := by
  rw [← nsmul_eq_mul]; exact Z.O.smul_of_tower_mem n hx

theorem ev_shift {R : Type} [CommRing R] (N : ℕ) (P Q : ℤ) {u : R}
    (hu : EM.ev (gA N P Q) (gB N P Q) Q u = 0) :
    EM.ev (fB N P) (fC N P Q) (-1) (1 + N * u) = 0 := by
  simp only [EM.ev, gA, gB, fB, fC] at hu ⊢
  push_cast at hu ⊢
  linear_combination (N : R) ^ 3 * hu

theorem hasChar_shift {x : Z.D} (hx : NonRat x) {N : ℕ} {P Q : ℤ}
    (h : EM.ev (fB N P) (fC N P Q) (-1) x = 0) : Z.HasChar x (fB N P) (fC N P Q) (-1) :=
  char_of_root' hx (by simpa [EM.ev, cub] using h)

section Fld

variable {L : Type} [Field L] [NumberField L] {u : 𝓞 L}

theorem exists_clear (V : Finset Place) (ψ : L →ₐ[ℚ] Z.D)
    (hgen : ∀ y : 𝓞 L, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2)
    (hu : ∀ v ∈ V, At v (ψ u)) :
    ∃ r ∈ admN (modV V), ∀ y : 𝓞 L, (r : Z.D) * ψ (y : L) ∈ Z.O := by
  obtain ⟨r, hr, hc, h⟩ := exists_coprime_clear V hu
  obtain ⟨t, ht, hd, h'⟩ := exists_coprime_clear V (x := ψ u * ψ u) fun v hv ↦ (hu v hv).mul (hu v hv)
  rw [Nat.cast_smul_eq_nsmul] at h h'
  refine ⟨r * t, ⟨mul_ne_zero hr ht, Nat.Coprime.mul_left hc hd⟩, fun y ↦ ?_⟩
  obtain ⟨i, j, k, rfl⟩ := hgen y
  have e : ((r * t : ℕ) : Z.D) * ψ (((i : 𝓞 L) + j * u + k * u ^ 2 : 𝓞 L) : L) =
      (((r * t : ℕ) * i : ℤ) : Z.D) + (t * j : ℤ) • (r • ψ u) + (r * k : ℤ) • (t • (ψ u * ψ u)) := by
    rw [coe_comb]
    simp only [map_add, map_mul, map_pow, map_intCast, sq, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    have c1 : ∀ (n : ℕ) (a z : Z.D), (n : Z.D) * (a * z) = a * (n * z) := fun n a z ↦
      (Nat.cast_commute n a).left_comm z
    simp only [mul_add, mul_assoc, c1 r (j : Z.D), c1 t (j : Z.D), c1 r (k : Z.D),
      c1 t (k : Z.D), c1 t (r : Z.D)]
  rw [e]
  exact Z.O.add_mem (Z.O.add_mem (intCast_mem_O _) (Z.O.smul_mem _ h)) (Z.O.smul_mem _ h')

theorem not_rat_shift {N : ℕ} (hN : N ≠ 0) (hu : (u : L) ∉ Set.range (algebraMap ℚ L)) :
    (1 + N * (u : L)) ∉ Set.range (algebraMap ℚ L) := by
  rintro ⟨q, hq⟩
  have hN' : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN
  refine hu ⟨(q - 1) / N, ?_⟩
  rw [map_div₀, map_sub, map_one, map_natCast, hq]
  field_simp
  ring

theorem mem_range_of_commute_shift (hL : finrank ℚ L = 3) (ψ : L →ₐ[ℚ] Z.D) {ω : L}
    (hω : ω ∉ Set.range (algebraMap ℚ L)) {c : Z.D} (hc : c * ψ ω = ψ ω * c) :
    ∃ l, ψ l = c := by
  obtain ⟨p, hp⟩ := exists_aeval_of_commute (nonRat_emb ψ hL hω) hc.symm
  exact ⟨aeval ω p, by rw [← aeval_algHom_apply, hp]⟩

/-- The conclusion of `Orbits` for one field and one unit. -/
theorem orbits_of_emb (hL : finrank ℚ L = 3) (ψ : L →ₐ[ℚ] Z.D) {N m l e M : ℕ} {P Q : ℤ}
    (hN : N ≠ 0) (hNl : N = m * l) (hu : EM.ev (gA N P Q) (gB N P Q) Q u = 0)
    (hnr : (u : L) ∉ Set.range (algebraMap ℚ L)) (s : (𝓞 L)ˣ)
    (hs : Algebra.norm ℚ ((s : 𝓞 L) : L) = 1) (hse : NearInt m ((s ^ e : (𝓞 L)ˣ) : 𝓞 L))
    (S : Finset Z.Dˣ) (hS : classNumber L ≤ M * S.card)
    (hin : ∀ g ∈ S, ∀ y : 𝓞 L, (m : Z.D) * cj g (ψ (y : L)) ∈ Z.O)
    (hsep : ∀ g ∈ S, ∀ h ∈ S, Conj (mkOrd Z).O (ψ (1 + N * (u : L))) g h → g = h) :
    ∃ T : Finset Z.Gamma, classNumber L ≤ M * T.card ∧
      (∀ t ∈ T, ∀ t' ∈ T, ∀ g : Z.Gamma, g * t * g⁻¹ = t' → t = t') ∧
      ∀ t ∈ T, Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1) ∧
        Z.InNO l (Z.elt t - 1) ∧
        ∃ (s' : Z.Gamma) (a b c : ℚ), Commute t s' ∧ Z.HasChar (Z.elt s') a b c ∧
          (Algebra.lmul ℚ L (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)).charpoly = cubPoly a b c := by
  classical
  set ω : L := 1 + N * (u : L) with hω
  set σ : L := (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L) with hσ
  have hωnr := not_rat_shift hN hnr
  have hωr : EM.ev (fB N P) (fC N P Q) (-1) ω = 0 := ev_shift N P Q (ev_coe hu)
  have hσn : Algebra.norm ℚ σ = 1 := by
    have : σ = ((s : 𝓞 L) : L) ^ e := by rw [hσ, Units.val_pow_eq_pow_val]; push_cast; rfl
    rw [this, map_pow, hs, one_pow]
  have key : ∀ g ∈ S, ∃ t : Z.Gamma, Z.elt t = cj g (ψ ω) ∧
      Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1) ∧
      Z.InNO l (Z.elt t - 1) ∧
      ∃ (s' : Z.Gamma) (a b c : ℚ), Commute t s' ∧ Z.HasChar (Z.elt s') a b c ∧
        (Algebra.lmul ℚ L σ).charpoly = cubPoly a b c := by
    intro g hg
    let φ := cjHom ψ g
    have hch := hasChar_shift (nonRat_emb φ hL hωnr) (ev_map φ hωr)
    have h1 : nrdQ (φ ω) = 1 := by
      have := (hasChar_iff.1 hch).2.2; linarith
    have h2 : φ ω - 1 = (l : Z.D) * ((m : Z.D) * φ u) := by
      rw [hω, map_add, map_one, map_mul, map_natCast, add_sub_cancel_left, hNl, mul_comm m l]
      push_cast; rw [mul_assoc]
    have h3 : (m : Z.D) * φ u ∈ Z.O := hin g hg u
    have h4 : φ ω ∈ Z.O := by
      rw [← sub_add_cancel (φ ω) 1, h2]
      exact Z.O.add_mem (natCast_mul_mem_O l h3) (ord Z).one_mem
    have h5 : φ σ ∈ Z.O := by
      obtain ⟨r, y, hy⟩ := hse
      have : σ = r + m * (y : L) := by rw [hσ, hy]; push_cast; rfl
      rw [this, map_add, map_mul, map_intCast, map_natCast]
      exact Z.O.add_mem (intCast_mem_O r) (hin g hg y)
    refine ⟨mkGam _ h1 h4, rfl, hch, ⟨_, h3, ?_⟩,
      mkGam _ ((nrdQ_emb φ hL σ).trans hσn) h5, _, _, _, ?_, hasChar _, charpoly_lmul hL φ σ⟩
    · rw [elt_mkGam, h2, natCast_zsmul, nsmul_eq_mul]
    · exact Subtype.ext (Subtype.ext (Units.ext ((Commute.all ω σ).map φ).eq))
  choose! f hf using key
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hS
    intro g hg h hh hgh
    refine hsep g hg h hh (conj_of_cj (γ := 1) (mkOrd Z).one_mem (by rw [inv_one]; exact (mkOrd Z).one_mem) ?_)

    rw [← (hf g hg).1, ← (hf h hh).1, hgh]; simp
  · intro t ht t' ht' γ hγ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 ht'
    rw [hsep g hg h hh (conj_of_cj (γ := ((γ : Z.G) : Z.Dˣ)) (elt_mem γ) (elt_mem γ⁻¹) ?_)]
    rw [← (hf g hg).1, ← (hf h hh).1, ← hγ]; rfl
  · intro t ht
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ht
    exact (hf g hg).2

end Fld

theorem orbits' (hE : CubicKernel.Core.Embed Z) : CubicKernel.Core.Orbits Z := by
  classical
  intro d
  let V : Finset Place := insert (placeOf 2 Nat.prime_two) d.Qv
  obtain ⟨m, ⟨hm0, hmc⟩, M, hM, H⟩ := exists_many (mkOrd Z) (modV_ne V)
  have hnd : ∀ v ∈ V, ¬ v.prime ∣ m := fun v hv h ↦
    (prime_prime v).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmc h (dvd_modV.2 hv))
  have hodd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 (by
    simpa using hnd _ (Finset.mem_insert_self _ _)))
  obtain ⟨e, he, He⟩ := exists_odd_exponent m hodd
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  refine ⟨m, e, 1 / M, hm0, fun v hv ↦ hnd v (Finset.mem_insert_of_mem hv), he, by positivity, ?_⟩
  rintro R N X P Q - - hram hin ⟨hN, -⟩ ⟨k, hk⟩ hmem L _ _ u hF s hs
  obtain ⟨-, -, hgen⟩ := hmem.props L u hF
  obtain ⟨hL, hu⟩ := hF
  have hu' : EM.ev (gA N P Q) (gB N P Q) Q u = 0 := hu
  have hmin := minpoly_eq hL hu' hgen
  obtain ⟨x, hx⟩ := hE _ _ _ (no_rat_root hmin) fun v hv ↦ hmem.inert _ (hram v hv)
  obtain ⟨ψ₀, hψ₀⟩ := exists_emb_root hL hu' hmin hx
  have hint : IsIntegral ℤ x := hψ₀ ▸ (RingOfIntegers.isIntegral_coe u).map (ψ₀.restrictScalars ℤ)
  obtain ⟨g₀, hg₀⟩ := exists_base V hint
  have hnr := not_rat hL hgen
  obtain ⟨S, hS, hSin, hsep⟩ := H (cjHom ψ₀ g₀).toRingHom (1 + N * (u : L))
    (exists_clear V (cjHom ψ₀ g₀) hgen fun v hv ↦ by rw [cjHom_apply, hψ₀]; exact hg₀ v hv)
    fun c ↦ mem_range_of_commute_shift hL (cjHom ψ₀ g₀) (not_rat_shift hN hnr)
  have hse : NearInt m ((s ^ e : (𝓞 L)ˣ) : 𝓞 L) := by
    rw [Units.val_pow_eq_pow_val]
    exact He _ _ _ u (fun p hp ↦ hmem.inert p (hin p hp)) hu' hgen
      (fun p hp ↦ not_dvd_one (Nat.prime_of_mem_primeFactors hp)) _
  obtain ⟨T, hT, hT'⟩ := orbits_of_emb hL (cjHom ψ₀ g₀) hN (hk.trans (mul_assoc m _ k)) hu' hnr
    s hs hse S hS hSin hsep
  refine ⟨T, ?_, fun t ht t' ht' g h ↦ hT'.1 t ht t' ht' g h, fun t ht ↦ ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hM']
    exact_mod_cast hT
  · obtain ⟨h1, ⟨y, hy, hy'⟩, h3⟩ := hT'.2 t ht
    exact ⟨h1, ⟨(k : ℤ) • y, Z.O.smul_mem _ hy, by rw [hy', smul_smul, Nat.cast_mul]⟩, h3⟩

end

end CubicKernel.Layers.OR
