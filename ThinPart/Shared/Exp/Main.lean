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

public import ThinPart.Shared.Exp.Act
public import ThinPart.GapTheory.WordBridge

@[expose] public section

set_option linter.all false

/-!
# The seed from an isotropic torus

We approximate a nilpotent vector `y` contracted by the torus by a primitive vector `x` of the
lattice, and the exponentials of multiples of `ad y` by automorphisms over `k` that normalize
the order, preserve the lattice and are deep on `T`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Tor Shared.Torus
  NumberField

noncomputable section

/-! ### A deep element of an infinite group -/

section Seed
variable {D : ℕ} {k L Γ : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] [Group Γ] [Infinite Γ] {c : Bracket D k} (ρ : Γ →* Mat D k)

theorem exists_deep (hρ : ∀ γ, ρ.toHomUnits γ ∈ autGroup c) (hinj : Function.Injective ρ)
    (hfg : (repLat ρ).FG) {N : ℕ} (hN : 0 < N) :
    ∃ b ∈ autGroup c, b ≠ 1 ∧ ∀ w : Pm L, Ig w (up L b) ∧ Cg w (ord w (N : L)) (up L b) := by
  obtain ⟨d, hd, hden⟩ := exists_nat_le hfg (span_intMat (k := k) (D := D))
  have hd' : ∀ γ, (d : k) • ρ γ ∈ intMat k D := fun γ => hden _ (mem_repLat ρ γ)
  obtain ⟨Y0, _, f, hf⟩ := exists_finite_code (k := k) (D := D) hd (Nat.mul_pos hd hN)
  obtain ⟨γ, δ, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun γ : Γ => f (ρ γ)
  have key : ∀ γ δ : Γ, f (ρ γ) = f (ρ δ) → ∀ w : Pm L,
      Cg w (ord w (N : L)) (up L (ρ.toHomUnits (δ⁻¹ * γ))) := fun γ δ e w => by
    obtain ⟨Z, hZ, eZ⟩ := hf _ _ (hd' γ) (hd' δ) e
    have e1 : ρ (δ⁻¹ * γ) - 1 = (N : k) • (((d : k) • ρ δ⁻¹) * Z) := by
      rw [map_mul, ← show ρ δ⁻¹ * ρ δ = 1 by rw [← map_mul, inv_mul_cancel, map_one], ← mul_sub,
        eZ, mul_smul_comm, smul_mul_assoc, smul_smul, Nat.cast_mul, mul_comm (d : k)]
    have h2 := dk_int ((intMat k D).mul_mem (hd' δ⁻¹) hZ) w
    have h3 : Dk w (ord w (N : L)) (ρ (δ⁻¹ * γ) - 1) := by
      rw [e1, dk_smul_iff hN, sub_self]; exact h2
    rwa [Dk, map_sub_one] at h3
  refine ⟨ρ.toHomUnits (δ⁻¹ * γ), hρ _, fun h => hne ?_, fun w => ⟨⟨?_, ?_⟩, key γ δ e w⟩⟩
  · have : δ⁻¹ * γ = 1 := hinj (by rw [map_one]; exact congrArg Units.val h)
    exact (inv_mul_eq_one.1 this).symm
  · exact (key γ δ e w).dm (ord_nat_nonneg w hN.ne')
  · rw [← map_inv, ← map_inv, _root_.mul_inv_rev, inv_inv]
    exact (key δ γ e.symm w).dm (ord_nat_nonneg w hN.ne')

end Seed

section Main
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] {c : Bracket D k} {M : Submodule (𝓞 k) (Vec D k)}
  {O : Submodule (𝓞 k) (Mat D k)} {B q : ℕ}

theorem Cp.em_of (C : Cp M φv L B q) {w : Pm L} {A : Mat D k}
    (hA : Dm w (2 * q + ord w (rc w : L)) (A.map (algebraMap k L))) : Em M (und k w) 1 A :=
  fun _ hx => C.pw_of (j := 1) (by rwa [Nat.cast_one, one_mul]) hx

/-- Uniform continuity on matrices of depth at least `-l`. -/
def UC (w : Pm L) (l : ℤ) (f : Mat D L → Mat D L) : Prop :=
  (∃ l' : ℤ, ∀ A, Dm w (-l) A → Dm w (-l') (f A)) ∧
    ∀ K : ℤ, ∃ K' : ℤ, ∀ A B, Dm w (-l) A → Dm w K' (B - A) → Dm w K (f B - f A)

theorem uc_id (w : Pm L) (l : ℤ) : UC w l fun A : Mat D L => A :=
  ⟨⟨l, fun _ h => h⟩, fun K => ⟨K, fun _ _ _ h => h⟩⟩

theorem uc_const (w : Pm L) (l : ℤ) (C : Mat D L) : UC w l fun _ => C :=
  let ⟨i, hi⟩ := exists_dm w C
  ⟨⟨-i, fun _ _ => by rwa [neg_neg]⟩, fun _ => ⟨0, fun _ _ _ _ => by rw [sub_self]; exact dm_zero⟩⟩

theorem UC.mul {w : Pm L} {l : ℤ} {f g : Mat D L → Mat D L} (hf : UC w l f) (hg : UC w l g) :
    UC w l fun A => f A * g A := by
  obtain ⟨⟨a, ha⟩, hf⟩ := hf
  obtain ⟨⟨b, hb⟩, hg⟩ := hg
  refine ⟨⟨a + b, fun A h => (ha A h).mul' (hb A h) (by omega)⟩, fun K => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = -(|a| + |b|) := ⟨_, rfl⟩
  have h1 := le_abs_self a; have h2 := le_abs_self b
  have h3 := abs_nonneg a; have h4 := abs_nonneg b
  have h5 := le_max_left K 0; have h6 := le_max_right K 0
  obtain ⟨K₁, hK₁⟩ := hf (max K 0 - 2 * m)
  obtain ⟨K₂, hK₂⟩ := hg (max K 0 - 2 * m)
  exact ⟨max K₁ K₂, fun A B hA hB => (dm_mul_sub (l := m) ((ha A hA).mono (by omega))
    ((hb A hA).mono (by omega)) (hK₁ A B hA (hB.mono (le_max_left _ _)))
    (hK₂ A B hA (hB.mono (le_max_right _ _))) (by omega) (by omega)).mono h5⟩

theorem uc_pow (w : Pm L) (l : ℤ) (n : ℕ) : UC w l fun A : Mat D L => A ^ n := by
  induction n with
  | zero => simpa using uc_const w l (1 : Mat D L)
  | succ n ih => simpa only [pow_succ] using ih.mul (uc_id w l)

theorem uc_expT (w : Pm L) (hD : D < rc w) (l K : ℤ) :
    ∃ K' : ℤ, ∀ A B : Mat D L, Dm w (-l) A → Dm w K' (B - A) → Dm w K (B ^ D - A ^ D) ∧
      ∀ t : L, Dp w 0 t → Dm w K (expT (t • B) - expT (t • A)) := by
  choose K' hK' using fun i : ℕ => (uc_pow (D := D) w l i).2 K
  refine ⟨∑ i ∈ range (D + 1), |K' i|, fun A B hA hB => ?_⟩
  have h : ∀ i ≤ D, Dm w K (B ^ i - A ^ i) := fun i hi => hK' i A B hA (hB.mono
    ((le_abs_self _).trans (single_le_sum (f := fun i => |K' i|) (fun _ _ => abs_nonneg _)
      (mem_range.2 (by omega)))))
  refine ⟨h D le_rfl, fun t ht => ?_⟩
  rw [expT, expT, ← sum_sub_distrib]
  refine dm_sum _ fun i hi => ?_
  rw [← smul_sub, _root_.smul_pow, _root_.smul_pow, ← smul_sub]
  exact Dm.smul' (dp_fact ((mem_range.1 hi).trans hD))
    (Dm.smul' ((ht.pow i).mono (j := 0) (by simp)) (h i (mem_range.1 hi).le) (l := K) (by omega))
    (by omega)

/-- A primitive vector of `M` close to a multiple of `y` of bounded denominator. -/
theorem Cp.exists_near (C : Cp M φv L B q) {w : Pm L}
    (hv : (rc (und k w) : 𝓞 k) ∉ (und k w).asIdeal ^ 2)
    {y : Vec D L} (hy0 : y ≠ 0) (hy : Fx (k := k) w y) (K : ℤ) :
    ∃ x ∈ M, x ∉ pw M (und k w) 1 ∧ ∃ u : k, Dv w (-q) (algebraMap k L u • y) ∧
      Dv w K (upv L x - algebraMap k L u • y) := by
  obtain ⟨a, ha, hd⟩ := exists_exact w hy0
  set d := ord w (y a)
  set K₁ := max K 0 + d + q + 1
  have hK := le_max_left K 0; have hK' := le_max_right K 0
  obtain ⟨x, hx⟩ := exists_apx_fx hy K₁
  have hxd : Dv w d (upv L x) := by simpa using (hx.mono (j := d) (by omega)).add hd
  have ha' : upv L x a ≠ 0 ∧ ord w (upv L x a) = d := by
    have h1 : ¬ Dp w (d + 1) (upv L x a) := fun h => by
      have := (dp_iff ha).1 (show Dp w (d + 1) (y a) by
        simpa using h.sub ((hx a).mono (j := d + 1) (by omega))); omega
    rw [dp_iff'] at h1
    push Not at h1
    exact ⟨h1.1, le_antisymm (by omega) ((dp_iff h1.1).1 (hxd a))⟩
  obtain ⟨e, he, he'⟩ := C.exists_prim ha'.1 (by rwa [ha'.2])
  have hlow : -q ≤ d + e * ord w (rc w : L) := by
    have := (dp_iff ha'.1).1 (dv_sc.1 (C.le' he) a); omega
  obtain ⟨b, hb, hxb⟩ := he
  have hb0 : algebraMap k L b ≠ 0 := (map_ne_zero _).2 (ne_zero_of_nmem hb)
  have hs0 : algebraMap k L (sc (und k w) e) ≠ 0 := (map_ne_zero _).2 (sc_ne _ _)
  have ho : ord w (algebraMap k L ((b : k) * sc (und k w) e)) = e * ord w (rc w : L) := by
    rw [map_mul, ord_mul hb0 hs0, ord_alg_unit hb, ord_sc, zero_add]
  have hu0 : algebraMap k L ((b : k) * sc (und k w) e) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hb0 hs0
  refine ⟨_, hxb, fun h => he' ?_, (b : k) * sc (und k w) e, ?_, ?_⟩
  · have := inv_smul_of_pw hv ((smul_mem_loc hb).1 h)
    rwa [smul_smul, show (rc (und k w) : k)⁻¹ * sc (und k w) e = sc (und k w) (e - 1) by
      rw [sub_eq_add_neg, add_comm, sc_add]; simp [sc]] at this
  · rw [dv_smul_iff hu0, ho]; exact hd.mono (by omega)
  · rw [← coe_smul', smul_smul, upv_smul', ← smul_sub, dv_smul_iff hu0, ho]
    exact hx.mono (by omega)

theorem dp_alg_coe (w : Pm L) (t : 𝓞 k) : Dp w 0 (algebraMap k L t) :=
  (dp_alg_zero w _).2 (dp_coe _ t)

theorem nilExp_smul {A : Mat D L} (h : A ^ D = 0) (t : L) : nilExp (t • A) = expT (t • A) :=
  nilExp_eq_expT (by rw [_root_.smul_pow, h, smul_zero])

/-- The conclusion of `SeedC` at one prime. -/
def SeedAt (c : Bracket D k) (M : Submodule (𝓞 k) (Vec D k)) (O : Submodule (𝓞 k) (Mat D k))
    (v : Pm k) (T : Finset (Pm k)) (n : ℕ) : Prop :=
  ∃ x ∈ M, ¬ InPow M v 1 x ∧ AgreeAt M v 1 (ad c x ^ D) 0 ∧
    ∀ t : 𝓞 k, ∃ g : (Mat D k)ˣ, (PreservesBracket c (g : Mat D k) ∧
      (∀ X, cju g X ∈ O ↔ X ∈ O) ∧ (∀ y, (g : Mat D k) *ᵥ y ∈ M ↔ y ∈ M) ∧
      ∀ w ∈ T, AgreeAt M w n (g : Mat D k) 1) ∧
      AgreeAt M v 1 (g : Mat D k) (expT ((t : k) • ad c x))

/-- The local step at `w`. -/
theorem exists_line (C : Cp M φv L B q) {w : Pm L} (hD : D < rc w)
    (hv : (rc (und k w) : 𝓞 k) ∉ (und k w).asIdeal ^ 2)
    (hbr : ∀ y ∈ M, ∀ z ∈ M, br c y z ∈ M) {y : Vec D L} (hy0 : y ≠ 0) (hy : Fx (k := k) w y)
    (hnil : ad (c.map (algebraMap k L)) y ^ D = 0) {H : Subgroup (Mat D k)ˣ}
    (hH : ∀ (r : k) (K : ℤ), ∃ g ∈ H,
        Dm w K ((up L g : Mat D L) - nilExp (algebraMap k L r • ad (c.map (algebraMap k L)) y)) ∧
        Dm w K ((((up L g)⁻¹ : (Mat D L)ˣ) : Mat D L) -
          nilExp (-(algebraMap k L r • ad (c.map (algebraMap k L)) y)))) :
    ∃ x ∈ M, ¬ InPow M (und k w) 1 x ∧ AgreeAt M (und k w) 1 (ad c x ^ D) 0 ∧
      ∀ t : 𝓞 k, ∃ g ∈ H, Em M (und k w) 0 (g : Mat D k) ∧
        Em M (und k w) 0 ((g⁻¹ : (Mat D k)ˣ) : Mat D k) ∧
        AgreeAt M (und k w) 1 (g : Mat D k) (expT ((t : k) • ad c x)) := by
  set K : ℤ := 2 * q + ord w (rc w : L)
  obtain ⟨Q, hQ⟩ := exists_ls w (c.map (algebraMap k L))
  obtain ⟨K', hK'⟩ := uc_expT (D := D) w hD (q + Q) K
  obtain ⟨x, hx, hx1, u, hu, hxu⟩ := C.exists_near hv hy0 hy (K' + Q)
  set A := algebraMap k L u • ad (c.map (algebraMap k L)) y with hAdef
  have hA : A ^ D = 0 := by rw [hAdef, _root_.smul_pow, hnil, smul_zero]
  have hA' : ad (c.map (algebraMap k L)) (algebraMap k L u • y) = A := ad_smul _ _ _
  obtain ⟨h1, h2⟩ := hK' A ((ad c x).map (algebraMap k L))
    (by rw [← hA']; exact ((hQ Q le_rfl).adm hu).mono (by omega))
    (by rw [← hA', ← ad_upv, ← ad_sub']; exact ((hQ Q le_rfl).adm hxu).mono (by omega))
  refine ⟨x, hx, hx1, Em.agree (C.em_of (w := w) ?_), fun t => ?_⟩
  · rw [sub_zero, Matrix.map_pow]; rwa [hA, sub_zero] at h1
  obtain ⟨g, hg, g1, g2⟩ := hH (t * u) K
  rw [map_mul, mul_smul, ← hAdef, nilExp_smul hA] at g1
  rw [map_mul, mul_smul, ← hAdef, ← neg_smul, nilExp_smul hA] at g2
  have ht := dp_alg_coe w t
  have e1 : Em M (und k w) 1 ((g : Mat D k) - expT ((t : k) • ad c x)) := C.em_of (w := w) (by
    rw [map_sub'', expT_map, map_smul'']; exact g1.trans (h2 _ ht).comm)
  have e2 : Em M (und k w) 1 (((g⁻¹ : (Mat D k)ˣ) : Mat D k) - expT (-((t : k) • ad c x))) :=
    C.em_of (w := w) (by
      rw [map_sub'', expT_map, Matrix.map_neg _ (map_neg _), map_smul'', ← neg_smul]
      exact g2.trans (h2 _ ht.neg).comm)
  have hD' : D < rc (und k w) := by rwa [rc_und]
  have hE := (em_ad (v := und k w) hbr hx).smul (dp_coe _ t)
  exact ⟨g, hg, e1.of_add (hE.expT hD'), e2.of_add (hE.neg.expT hD'), e1.agree⟩

/-- Global preservation from local preservation. -/
theorem iff_of_loc {V : Type} [AddCommGroup V] [Module k V] [Module (𝓞 k) V]
    [IsScalarTower (𝓞 k) k V] {N : Submodule (𝓞 k) V}
    (hden : ∀ x, ∃ n : ℕ, 0 < n ∧ (n : k) • x ∈ N) (f f' : V → V) (hf : ∀ x, f (f' x) = x)
    (hf' : ∀ x, f' (f x) = x) (h : ∀ w : Pm L, ∀ x ∈ loc N (und k w), f x ∈ loc N (und k w))
    (h' : ∀ w : Pm L, ∀ x ∈ loc N (und k w), f' x ∈ loc N (und k w)) (x : V) :
    f x ∈ N ↔ x ∈ N := by
  have key : ∀ f : V → V, (∀ w : Pm L, ∀ x ∈ loc N (und k w), f x ∈ loc N (und k w)) →
      ∀ x ∈ N, f x ∈ N := fun f h x hx => mem_of_loc (hden _) fun v => by
    obtain ⟨w, rfl⟩ := exists_over (L := L) v
    exact h w x (mem_loc_of_mem hx)
  exact ⟨fun hx => hf' x ▸ key f' h' _ hx, key f h x⟩

theorem em_cju {v : Pm k} (hE : ∀ X, X ∈ loc O v ↔ ∀ y ∈ M, X *ᵥ y ∈ pw M v 0)
    {g : (Mat D k)ˣ} (h : Em M v 0 (g : Mat D k))
    (h' : Em M v 0 ((g⁻¹ : (Mat D k)ˣ) : Mat D k)) {X : Mat D k} (hX : X ∈ loc O v) :
    cju g X ∈ loc O v :=
  (hE _).2 fun y hy => (h.mul (em_of ((hE X).1 hX))).mul h' y (mem_loc_of_mem hy)

variable {hc : IsSemisimple c} {g₀ : Mat D k} (G : GTor hc L g₀)

/-- The seed at one prime. -/
theorem seedAt (hr : 0 < G.S.r) (hsp : Submodule.span k (qs c : Set (Mat D k)) = ⊤)
    (hseed : ∀ N : ℕ, 0 < N → ∃ b ∈ autGroup c, b ≠ 1 ∧
      ∀ w : Pm L, Ig w (up L b) ∧ Cg w (ord w (N : L)) (up L b))
    (hM : IsLattice M) (hbr : ∀ y ∈ M, ∀ z ∈ M, br c y z ∈ M) (hO : O.FG)
    (hO' : Submodule.span k (O : Set (Mat D k)) = ⊤) {w : Pm L} (hD : D < rc (und k w))
    (hv : (rc (und k w) : 𝓞 k) ∉ (und k w).asIdeal ^ 2)
    (hE : ∀ X, X ∈ loc O (und k w) ↔ ∀ y ∈ M, X *ᵥ y ∈ pw M (und k w) 0)
    {l : Fin G.S.r → ℤ} {i : Fin G.S.m} (hl : dtr G w l i ≠ 0)
    (T : Finset (Pm k)) (n : ℕ) (hT : und k w ∉ T) : SeedAt c M O (und k w) T n := by
  obtain ⟨B, q, C⟩ := exists_cpv L hM
  obtain ⟨B', q', C'⟩ := exists_cpm L hO hO'
  have hP : 0 < ∏ v ∈ T, rc v := prod_pos fun v _ => (rc_prime v).pos
  obtain ⟨o, ho⟩ := exists_ord_le (L := L) hP
  have hB : 0 < B * B' := Nat.mul_pos C.pos C'.pos
  obtain ⟨s, y, hy0, hy, hf, hH⟩ := exists_expand G hr hsp hseed hl (Nat.mul_pos hB hP)
    (2 * q + 2 * q' + n * o)
  obtain ⟨x, hx, hx1, hx2, hx3⟩ := exists_line C (by rwa [← rc_und (k := k)]) hv hbr hy0 hf
    (pow_card_eq_zero (hy.nil G.ss)) hH
  refine ⟨x, hx, hx1, hx2, fun t => ?_⟩
  obtain ⟨g, hg, g1, g2, g3⟩ := hx3 t
  have pv : ∀ g ∈ offG L c (und k w) (B * B' * ∏ v ∈ T, rc v) (2 * q + 2 * q' + n * o),
      Em M (und k w) 0 (g : Mat D k) →
      ∀ w' : Pm L, ∀ x ∈ loc M (und k w'), (g : Mat D k) *ᵥ x ∈ loc M (und k w') :=
    fun g hg g1 w' x hx => by
      by_cases e : und k w' = und k w
      · rw [e] at hx ⊢; simpa only [pw_zero] using g1 x hx
      · exact pres_v C ((dvd_mul_right _ _).mul_right _) (by omega) hg e hx
  have pm : ∀ g ∈ offG L c (und k w) (B * B' * ∏ v ∈ T, rc v) (2 * q + 2 * q' + n * o),
      Em M (und k w) 0 (g : Mat D k) → Em M (und k w) 0 ((g⁻¹ : (Mat D k)ˣ) : Mat D k) →
      ∀ w' : Pm L, ∀ X ∈ loc O (und k w'), cju g X ∈ loc O (und k w') :=
    fun g hg g1 g2 w' X hX => by
      by_cases e : und k w' = und k w
      · rw [e] at hX ⊢; exact em_cju hE g1 g2 hX
      · exact pres_m C' ((dvd_mul_left _ _).mul_right _) (by omega) hg e hX
  refine ⟨g, ⟨offG_le hg, iff_of_loc C'.den (cju g) (cju g⁻¹) (fun _ => cju_cju_inv g) (fun _ => cju_inv_cju g)
    (pm g hg g1 g2) (pm g⁻¹ (inv_mem hg) g2 (by rwa [inv_inv])),
    iff_of_loc C.den _ _ (fun x => by rw [mulVec_mulVec, Units.mul_inv, one_mulVec])
      (fun x => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]) (pv g hg g1)
      (pv g⁻¹ (inv_mem hg) g2), fun v hv' => ?_⟩, g3⟩
  obtain ⟨w', rfl⟩ := exists_over (L := L) v
  have hd : rc w' ∣ ∏ v ∈ T, rc v := rc_und (k := k) w' ▸ dvd_prod_of_mem rc hv'
  have hle : ord w' (rc w' : L) ≤ o := by
    obtain ⟨m, hm⟩ := hd
    have := ho w'
    rw [hm] at this hP
    rw [Nat.cast_mul, ord_mul (rc_ne w') (Nat.cast_ne_zero.2 (right_ne_zero_of_mul hP.ne'))] at this
    have := ord_nat_nonneg w' (right_ne_zero_of_mul hP.ne')
    omega
  refine Em.agree fun z hz => C.pw_of ?_ hz
  rw [map_sub_one]
  refine (cg_of_offG hg (fun e => hT (e ▸ hv')) (hd.mul_left _)).mono ?_
  have := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg n)
  push_cast; omega

end Main

end

end Shared.Exp

namespace Shared

open Shared.Exp Shared.Tor LieArith NumberField ThinPart

/-- **Expansion.** -/
theorem expandC (A : Amb) : ExpandC A := by
  rintro ⟨p₀, h₀⟩
  refine ⟨max p₀ A.n, fun P r M v hM hbr hp hv hd hE T n hT => ?_⟩
  obtain ⟨h, hh, w, μ, rfl, hμ, h0⟩ := h₀ P r M v hM hbr (lt_of_le_of_lt (le_max_left _ _) hp)
    hv hd hE
  have hD : P.D < chr (w.under (𝓞 P.k)) :=
    (GapTheory.dim_le_n P).trans_lt (lt_of_le_of_lt (le_max_right _ _) hp)
  obtain ⟨g, G, t, hr, -, ht⟩ := exists_gtor_of_hgram P.simple.2.1 P.simple.1 hh
  obtain ⟨l, i, hl⟩ := exists_dtr G ht (w := w) hμ h0
  have hfg := fg_repLat r.integral r.span
  have := infinite_lat P.toLat
  have hsp : Submodule.span P.k (qs P.ck : Set (Mat P.D P.k)) = ⊤ :=
    top_le_iff.1 (r.span ▸ Submodule.span_mono (by
      rintro _ ⟨γ, rfl⟩; exact mem_qs (g := r.σ.toHomUnits γ) (r.aut γ)))
  exact seedAt G hr hsp (fun N hN => exists_deep r.σ r.aut (OrbitGeom.σ_injective r) hfg hN) hM hbr
    hfg (by rw [repLat, Submodule.span_span_of_tower, r.span]) hD hv hE hl T n hT

end Shared
