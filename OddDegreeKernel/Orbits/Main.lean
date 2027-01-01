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

public import OddDegreeKernel.Orbits.Field
import all OddDegreeKernel.Orbits.Field

/-! # The weighted orbit count -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open OddDegreeKernel Inputs LayerPart.Ord LayerPart.Loc LayerPart.Ap LayerPart.Gen NumberField Polynomial
  Module Filter

noncomputable section

variable {Z : Setup}

theorem natCast_mul_mem_O (n : ℕ) {x : Z.D} (hx : x ∈ Z.O) : (n : Z.D) * x ∈ Z.O := by
  rw [← nsmul_eq_mul]; exact Z.O.smul_of_tower_mem n hx

section Fld

variable {g : ℤ[X]} {L : Type} [Field L] [NumberField L] (E : Fld Z.n g L)

/-- The conclusion of `Orbits` for one field and one unit. -/
theorem orbits_of_emb (ψ : L →ₐ[ℚ] Z.D) {N m l e M : ℕ} (hNl : N = m * l)
    (hnorm : Algebra.norm ℚ (tOf N E.u) = 1) (s : (𝓞 L)ˣ) (hs : NormOne s)
    (hse : ∃ (r : ℤ) (w : 𝓞 L), w ∈ Zu E ∧ (s : 𝓞 L) ^ e = r + m * w)
    (S : Finset Z.Dˣ)
    (hin : ∀ y ∈ S, ∀ w ∈ Zu E, (m : Z.D) * cj y (ψ (w : L)) ∈ Z.O)
    (hsep : ∀ y ∈ S, ∀ h ∈ S, Conj (mkOrd Z).O (ψ (tOf N E.u)) y h → y = h)
    (hS : classNumber L * idx E.u ≤ 2 * M * ∑ y ∈ S, centIdx Z (cjHom ψ y)) :
    ∃ T : Finset (L →ₐ[ℚ] Z.D),
      classNumber L * idx E.u ≤ 2 * M * ∑ φ ∈ T, centIdx Z φ ∧
      (∀ φ ∈ T, ∀ φ' ∈ T, ∀ k : Z.Gamma,
        Z.elt k * φ (tOf N E.u) * Z.elt k⁻¹ = φ' (tOf N E.u) → φ = φ') ∧
      ∀ φ ∈ T, ∃ t s' : Z.Gamma, Z.elt t = φ (tOf N E.u) ∧ Z.InNO l (Z.elt t - 1) ∧
        Z.elt s' = φ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L) := by
  classical
  refine ⟨S.image (cjHom ψ), ?_, ?_, ?_⟩
  · rw [Finset.sum_image]
    · exact hS
    intro y hy h hh hyh
    refine hsep y hy h hh (conj_of_cj (γ := 1) (mkOrd Z).one_mem
      (by rw [inv_one]; exact (mkOrd Z).one_mem) ?_)
    rw [← cjHom_apply, ← cjHom_apply, hyh]; simp
  · intro φ hφ φ' hφ' γ hγ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hφ
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hφ'
    rw [hsep y hy h hh (conj_of_cj (γ := ((γ : Z.G) : Z.Dˣ)) (elt_mem γ) (elt_mem γ⁻¹) hγ)]
  · intro φ hφ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hφ
    set φ := cjHom ψ y
    have h1 : nrdQ (φ (tOf N E.u)) = 1 := (nrdQ_emb' E.rank φ _).trans hnorm
    have h2 : φ (tOf N E.u) - 1 = (l : Z.D) * ((m : Z.D) * φ E.u) := by
      rw [tOf, map_add, map_one, map_mul, map_natCast, add_sub_cancel_left, hNl, mul_comm m l]
      push_cast; rw [mul_assoc]
    have h3 : (m : Z.D) * φ E.u ∈ Z.O := hin y hy _ (Algebra.self_mem_adjoin_singleton ℤ E.u)
    have h4 : φ (tOf N E.u) ∈ Z.O := by
      rw [← sub_add_cancel (φ (tOf N E.u)) 1, h2]
      exact Z.O.add_mem (natCast_mul_mem_O l h3) Z.maxO.1.one_mem
    have hσ : (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L) = ((s : 𝓞 L) : L) ^ e := by
      rw [Units.val_pow_eq_pow_val]; push_cast; rfl
    have h5 : φ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L) ∈ Z.O := by
      obtain ⟨r, w, hw, hrw⟩ := hse
      rw [Units.val_pow_eq_pow_val, hrw]
      have : (((r : 𝓞 L) + m * w : 𝓞 L) : L) = r + m * (w : L) := by push_cast; rfl
      rw [this, map_add, map_mul, map_intCast, map_natCast]
      exact Z.O.add_mem (show (r : Z.D) ∈ Z.O from (toSubalg Z.maxO.1).intCast_mem r) (hin y hy w hw)
    have h6 : nrdQ (φ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)) = 1 := by
      rw [nrdQ_emb' E.rank, hσ, map_pow, hs, one_pow]
    refine ⟨mkGam _ h1 h4, mkGam _ h6 h5, rfl, ⟨_, h3, ?_⟩, rfl⟩
    change φ (tOf N E.u) - 1 = _
    rw [h2, natCast_zsmul, nsmul_eq_mul]

end Fld

theorem inv_cj_mem {L : Type} [Field L] [NumberField L] (hL : finrank ℚ L = Z.n)
    (ψ : L →ₐ[ℚ] Z.D) (s : (𝓞 L)ˣ) (hs : NormOne s) (y : Z.Dˣ)
    (h : cj y (ψ ((s : 𝓞 L) : L)) ∈ Z.O) : cj y (ψ (((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L)) ∈ Z.O := by
  have h' := inv_mem_O (x := cjHom ψ y ((s : 𝓞 L) : L)) h ((nrdQ_emb' hL _ _).trans hs)
  have e1 : (((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = ((s : 𝓞 L) : L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    exact_mod_cast s.inv_mul
  rw [e1]
  rwa [← map_inv₀] at h'

open Classical in
/-- A prime dividing `modV` of `{2} ∪ Qv` is `2` or divides the level. -/
theorem dvd_level_of_dvd_modV (d : Datum Z) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : p ∣ modV (insert (placeOf 2 Nat.prime_two) d.Qv)) : p ∣ d.level := by
  have hv : placeOf p hp ∈ insert (placeOf 2 Nat.prime_two) d.Qv :=
    dvd_modV.1 (by rwa [prime_placeOf])
  rcases Finset.mem_insert.1 hv with h | h
  · have := congrArg Place.prime h
    rw [prime_placeOf, prime_placeOf] at this
    omega
  · have := Finset.dvd_prod_of_mem (fun v : Place ↦ v.prime ^ d.k0) h
    simp only [prime_placeOf] at this
    exact (dvd_pow_self p (by have := d.k0_pos; omega)).trans (this.trans (dvd_mul_left _ _))

theorem orbits' (hE : Inputs.Embed Z) : Inputs.Orbits Z := by
  classical
  intro d
  let V : Finset Place := insert (placeOf 2 Nat.prime_two) d.Qv
  obtain ⟨m, ⟨hm0, hmc⟩, M, hM, H⟩ := exists_weighted (mkOrd Z) (modV_ne V)
  have hnd : ∀ v ∈ V, ¬ v.prime ∣ m := fun v hv h ↦
    (prime_prime v).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmc h (dvd_modV.2 hv))
  have hnd2 : ¬ 2 ∣ m := by simpa using hnd _ (Finset.mem_insert_self _ _)
  have hodd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hnd2)
  obtain ⟨e, he, He⟩ := exists_odd_exponent Z.odd m hodd
  have hM' : (0 : ℝ) < 2 * M := by positivity
  refine ⟨2 * m, e, 1 / (2 * M), by omega, fun v hv h ↦ ?_, he, by positivity, ?_⟩
  · rcases (prime_prime v).dvd_mul.1 h with h | h
    · have := Nat.le_of_dvd two_pos h
      have := (d.adm v hv).1
      have := Z.five_le
      omega
    · exact hnd v (Finset.mem_insert_of_mem hv) h
  rintro R η N - - hram hin ⟨hN, -, hNi, -⟩ ⟨k, hk⟩
  have hexp : 0 < (Z.n : ℝ) - 11 / 10 := by
    have : (5 : ℝ) ≤ Z.n := by exact_mod_cast Z.five_le
    linarith
  filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop ((2 * (Z.n * Z.n) : ℕ) : ℝ)]
    with X hX g hmem L _ _ u hF s hs hsu
  have hinert : ∀ p ∈ R.inert, InertMod p g := fun p hp ↦
    hmem.inert p (Nat.mem_primeFactors.2 ⟨R.inert_prime p hp, hNi p hp, hN⟩)
      fun hq ↦ (R.adm p hq).2.2 hp
  have h2 : InertMod 2 g := hinert 2 (hin 2 (Nat.mem_primeFactors.2
    ⟨Nat.prime_two, dvd_mul_right _ _, by omega⟩))
  have hirr : Irreducible g := hmem.monic.irreducible_of_irreducible_map _ _ h2
  let E : Fld Z.n g L := ⟨u, hmem.monic, hmem.deg, hirr, hF.1, hF.2⟩
  obtain ⟨-, hlen, hpf⟩ := hmem.props L u hF
  have hc : idx u ≠ 0 := E.idx_ne_zero
  have hcop : Nat.Coprime (idx u) N := Nat.coprime_of_dvd fun p hp h1 h2 ↦
    (hpf p (Nat.mem_primeFactors.2 ⟨hp, h1, hc⟩)).2.1 h2
  have hmN : m ∣ N := ⟨2 * d.level * k, by rw [hk]; ring⟩
  have hcopV : Nat.Coprime (idx u) (modV V) := Nat.coprime_of_dvd fun p hp h1 h2 ↦ by
    have hpv := hpf p (Nat.mem_primeFactors.2 ⟨hp, h1, hc⟩)
    have := Z.five_le
    exact hpv.2.1 ((dvd_level_of_dvd_modV d hp (by omega) h2).trans
      ⟨2 * m * k, by rw [hk]; ring⟩)
  have hbig : ∀ p ∈ (idx u).primeFactors,
      2 * (finrank ℚ L * ArithmeticFunction.cardFactors (idx u)) ≤ p := fun p hp ↦ by
    have h1 : ((2 * (Z.n * Z.n) : ℕ) : ℝ) < p := hX.trans_lt (hpf p hp).2.2
    rw [hF.1, ArithmeticFunction.cardFactors_apply]
    refine le_trans ?_ (Nat.cast_lt.1 h1).le
    gcongr; simp only [Inputs.rk] at hlen; omega
  obtain ⟨x, hx⟩ := hE _ E.monicQ E.degQ E.irrQ fun v hv ↦ irr_loc E.monic (hinert _ (hram v hv))
  obtain ⟨ψ₀, -⟩ := exists_emb_poly E.irrQ E.monicQ (E.degQ.trans E.rank.symm)
    (by rw [aeval_castP]; exact E.rootQ) hx
  obtain ⟨ψ, W, hW, hr⟩ := exists_wdat E V ψ₀ fun v hv hram' ↦
    (hpf _ (Nat.mem_primeFactors.2 ⟨prime_prime v, hv, hc⟩)).2.1 (hNi _ (hram v hram'))
  have H' := H (Zu E) W (tOf N u) (by rw [hF.1]; exact Z.odd) hcopV
    ⟨hm0, (hcop.coprime_dvd_right hmN).symm⟩ hr hbig
  rw [hW] at H'
  obtain ⟨S, hSin, hsep, hS⟩ := H' (fun c ↦ mem_range_of_commute' E ψ hN)
    (fun s hs y ↦ inv_cj_mem E.rank ψ s hs y)
  have hse := exists_nearInt E (He g E.monic E.deg fun p hp ↦ hinert p (hin p
    (Nat.primeFactors_mono (dvd_mul_left m 2) (by omega) hp))) hsu
  obtain ⟨T, hT, hT1, hT2⟩ := orbits_of_emb E ψ (l := 2 * d.level * k) (by rw [hk]; ring)
    (norm_tOf E hN Z.odd hmem.region.2.2.1) s hs hse S hSin hsep hS
  refine ⟨T, ?_, hT1, fun φ hφ ↦ ?_⟩
  · rw [one_div, mul_assoc, inv_mul_le_iff₀ hM']
    exact_mod_cast hT
  · obtain ⟨t, s', h1, ⟨y, hy, hy'⟩, h3⟩ := hT2 φ hφ
    refine ⟨t, s', h1, ⟨((2 * k : ℕ) : ℤ) • y, Z.O.smul_mem _ hy, ?_⟩, h3⟩
    rw [hy', smul_smul, ← Nat.cast_mul]; congr 2; ring

end

end CountPart.OR
