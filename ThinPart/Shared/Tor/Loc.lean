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

public import ThinPart.Shared.Tor.Expand

@[expose] public section

set_option linter.all false

/-!
# Auxiliary facts for the realization

Residues at primes of degree one, a finite spanning family modulo such a prime, localization
of a lattice of matrices at a rational prime, and congruences for units off a set of primes.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Torus NumberField

noncomputable section

/-! ### Uniform bounds -/

section Bd
variable {L : Type} [Field L] [NumberField L] {D : ℕ}

theorem dp_of_den {w : Pm L} {d : ℕ} (hd : 0 < d) {x : L} (h : IsIntegral ℤ ((d : L) * x)) :
    Dp w (-ord w (d : L)) x := by
  have := (dp_mul_iff (Nat.cast_ne_zero.2 hd.ne')).1 (dp_int w h)
  rwa [zero_sub] at this

/-- A bound for the denominators of finitely many elements at all primes. -/
theorem exists_bd {ι : Type} [Fintype ι] (f : ι → L) :
    ∃ l : ℕ, ∀ (w : Pm L) i, Dp w (-l) (f i) := by
  obtain ⟨d, hd, h⟩ := exists_den_fintype f
  obtain ⟨q, hq⟩ := exists_ord_le (L := L) hd
  exact ⟨q, fun w i => (dp_of_den hd (h i)).mono (by have := hq w; omega)⟩

theorem exists_bdm {ι : Type} [Fintype ι] (f : ι → Mat D L) :
    ∃ l : ℕ, ∀ (w : Pm L) i, Dm w (-l) (f i) :=
  let ⟨l, h⟩ := exists_bd fun p : ι × Fin D × Fin D => f p.1 p.2.1 p.2.2
  ⟨l, fun w i a b => h w (i, a, b)⟩

/-- At a prime of degree one every residue is rational. -/
theorem exists_res_nat {w : Pm L} (hw : (Ideal.absNorm w.asIdeal).Prime) {x : L}
    (hx : Dp w 0 x) : ∃ n : ℕ, Dp w 1 (x - n) := by
  obtain ⟨a, ha⟩ := exists_res hx
  have hc : Nat.card (𝓞 L ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 L ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (hc ▸ hw.ne_zero)
  have := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  have : NeZero (Ideal.absNorm w.asIdeal) := ⟨hw.ne_zero⟩
  let e := ZMod.ringEquivOfPrime (R := 𝓞 L ⧸ w.asIdeal) hw (by rw [← Nat.card_eq_fintype_card, hc])
  obtain ⟨z, hz⟩ := e.surjective (Ideal.Quotient.mk _ a)
  refine ⟨z.val, ha.trans ?_⟩
  have : a - (z.val : 𝓞 L) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq, map_natCast, ← hz, ← map_natCast e, ZMod.natCast_zmod_val]
  have := dp_one_coe.2 this
  change Dp w 1 (algebraMap (𝓞 L) L _) at this
  rwa [map_sub, map_natCast] at this

end Bd

/-! ### A finite spanning family -/

section Fam
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem upv_smul (r : k) (x : Vec D k) (b : Fin D) :
    upv L (r • x) b = algebraMap k L r * upv L x b := map_mul (algebraMap k L) r (x b)

variable (L) in
/-- Finitely many elements of a spanning group whose span fills every layer at the primes of
degree one. -/
theorem exists_fam {Γ : Type} [Group Γ] (ρ : Γ →* Mat D k)
    (hfg : (repLat ρ).FG) (hsp : Submodule.span k (Set.range ρ) = ⊤) :
    ∃ (F : Finset (Mat D k)ˣ) (M : ℕ), 0 < M ∧ (∀ g ∈ F, ∃ γ, ρ.toHomUnits γ = g) ∧
      ∀ w : Pm L, (Ideal.absNorm w.asIdeal).Prime →
      ∀ (i : ℤ) (Λ : AddSubgroup (Vec D k)) (x : Vec D k),
        (∀ y, Dv w (i + 1) (upv L y) → y ∈ Λ) →
        (∀ g ∈ F, (g : Mat D k) *ᵥ x ∈ Λ ∧ Dv w i (upv L ((g : Mat D k) *ᵥ x))) →
        ∀ A ∈ intMat k D, M • (A *ᵥ x) ∈ Λ := by
  classical
  obtain ⟨M, hM, hMO⟩ := exists_nat_le (fg_intMat (k := k) (m := D)) (M := repLat ρ)
    (by rw [repLat, Submodule.span_span_of_tower, hsp])
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := 𝓞 k)
    (Set.range ρ)).1 hfg
  have ht' : ∀ y : t, ∃ γ, ρ γ = y := fun y => ht y.2
  choose g hg using ht'
  refine ⟨univ.image fun y => ρ.toHomUnits (g y), M, hM, fun g' hg' => ?_,
    fun w hw i Λ x hΛ hx A hA => ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_image.1 hg'; exact ⟨_, rfl⟩
  rw [← smul_mulVec, ← Nat.cast_smul_eq_nsmul k]
  have hA' : (M : k) • A ∈ Submodule.span (𝓞 k) (t : Set (Mat D k)) := e ▸ hMO A hA
  generalize (M : k) • A = B at hA'
  suffices H : Dv w i (upv L (B *ᵥ x)) ∧ ∀ θ : 𝓞 k, (θ : k) • (B *ᵥ x) ∈ Λ by
    simpa using H.2 1
  induction hA' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h1, h2⟩ := hx _ (mem_image_of_mem (fun y => ρ.toHomUnits (g y)) (mem_univ ⟨y, hy⟩))
    change ρ (g ⟨y, hy⟩) *ᵥ x ∈ Λ at h1
    change Dv w i (upv L (ρ (g ⟨y, hy⟩) *ᵥ x)) at h2
    rw [hg] at h1 h2
    refine ⟨h2, fun θ => ?_⟩
    have hθ : Dp w 0 (algebraMap k L θ) := dp_int w (θ.isIntegral_coe.map (algebraMap k L).toIntAlgHom)
    obtain ⟨n, hn⟩ := exists_res_nat hw hθ
    have h3 := hΛ (((θ : k) - n) • (y *ᵥ x)) fun b => by
      have := hn.mul' (h2 b) (l := i + 1) (by omega)
      rw [upv_smul, map_sub, map_natCast]; exact this
    have h4 := add_mem h3 (nsmul_mem h1 n)
    rwa [sub_smul, Nat.cast_smul_eq_nsmul, sub_add_cancel] at h4
  | zero => exact ⟨by simpa using dv_zero, fun θ => by simp⟩
  | add y z _ _ h1 h2 =>
    rw [add_mulVec]
    exact ⟨by rw [map_add]; exact h1.1.add h2.1, fun θ => by
      rw [smul_add]; exact add_mem (h1.2 θ) (h2.2 θ)⟩
  | smul r y _ h =>
    rw [← algebraMap_smul k r y, smul_mulVec]
    refine ⟨fun b => ?_, fun θ => ?_⟩
    · have hr : Dp w 0 (algebraMap k L r) :=
        dp_int w (r.isIntegral_coe.map (algebraMap k L).toIntAlgHom)
      rw [upv_smul]
      exact hr.mul' (h.1 b) (l := i) (by omega)
    · rw [smul_smul]; exact h.2 (θ * r)

end Fam

/-! ### Localization at a rational prime -/

section Loc
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- Depth of a matrix over `k` at a prime of `L`. -/
abbrev Dk (w : Pm L) (i : ℤ) (X : Mat D k) : Prop := Dm w i (X.map (algebraMap k L))

theorem dk_int {X : Mat D k} (h : X ∈ intMat k D) (w : Pm L) : Dk w 0 X := fun a b =>
  dp_int w ((mem_intMat.1 h a b).map (algebraMap k L).toIntAlgHom)

theorem int_of_dk {X : Mat D k} (h : ∀ w : Pm L, Dk w 0 X) : X ∈ intMat k D :=
  mem_intMat.2 fun a b => (isIntegral_algebraMap_iff (B := L)).1 (int_of_dp fun w => h w a b)

theorem dk_smul_iff {w : Pm L} {i : ℤ} {n : ℕ} (hn : 0 < n) {X : Mat D k} :
    Dk w i ((n : k) • X) ↔ Dk w (i - ord w (n : L)) X := by
  rw [Dk, Matrix.map_smul' _ _ _ (map_mul _), map_natCast, dm_smul_iff (Nat.cast_ne_zero.2 hn.ne')]

theorem dk_sub {w : Pm L} {i : ℤ} {X Y : Mat D k} (h : Dk w i (X - Y)) :
    Dm w i (X.map (algebraMap k L) - Y.map (algebraMap k L)) := by
  rwa [Dk, Matrix.map_sub _ (map_sub _)] at h

theorem dk_sub' {w : Pm L} {i : ℤ} {X Y : Mat D k}
    (h : Dm w i (X.map (algebraMap k L) - Y.map (algebraMap k L))) : Dk w i (X - Y) := by
  rwa [Dk, Matrix.map_sub _ (map_sub _)]

/-- A matrix integral above `p` has a denominator prime to `p`. -/
theorem exists_cop_den {p : ℕ} (hp : p.Prime) {X : Mat D k}
    (h : ∀ w : Pm L, rc w = p → Dk w 0 X) : ∃ m : ℕ, ¬ p ∣ m ∧ (m : k) • X ∈ intMat k D := by
  obtain ⟨n, hn, hX⟩ := exists_nat_smul_mem_intMat X
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  refine ⟨m, hm, int_of_dk (L := L) fun w => ?_⟩
  by_cases hw : rc w = p
  · rw [dk_smul_iff (Nat.pos_of_ne_zero fun e => hm (by rw [e]; exact dvd_zero p)),
      ord_nat_eq_zero (hw ▸ hm), sub_zero]
    exact h w hw
  · have h1 := dk_int hX w
    rw [Nat.cast_mul, mul_smul, dk_smul_iff (pow_pos hp.pos e),
      ord_nat_eq_zero fun d => hw ((Nat.prime_dvd_prime_iff_eq (rc_prime w) hp).1
        ((rc_prime w).dvd_of_dvd_pow d)), sub_zero] at h1
    exact h1

/-- Membership in `O` after localizing at `p`. -/
def Lc (O : Submodule (𝓞 k) (Mat D k)) (p : ℕ) (X : Mat D k) : Prop :=
  ∃ m : ℕ, ¬ p ∣ m ∧ (m : k) • X ∈ O

theorem pos_of_ndvd {p m : ℕ} (h : ¬ p ∣ m) : 0 < m :=
  Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero p)

variable {O : Submodule (𝓞 k) (Mat D k)} {p : ℕ}

theorem lc_of_mem {X : Mat D k} (hp : p.Prime) (h : X ∈ O) : Lc O p X :=
  ⟨1, hp.not_dvd_one, by simpa using h⟩

theorem Lc.add {X Y : Mat D k} (hp : p.Prime) (h : Lc O p X) (h' : Lc O p Y) : Lc O p (X + Y) :=
  let ⟨m, hm, h⟩ := h; let ⟨m', hm', h'⟩ := h'
  ⟨m * m', fun d => (hp.dvd_mul.1 d).elim hm hm', by
    rw [smul_add]; exact add_mem (nat_smul_mem_mul O m' h) (mul_comm m' m ▸ nat_smul_mem_mul O m h')⟩

theorem Lc.of_smul {X : Mat D k} (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m)
    (h : Lc O p ((m : k) • X)) : Lc O p X :=
  let ⟨m', hm', h'⟩ := h
  ⟨m' * m, fun d => (hp.dvd_mul.1 d).elim hm' hm, by rwa [Nat.cast_mul, mul_smul]⟩

/-- Local-global principle. -/
theorem mem_of_lc {X : Mat D k} (h0 : ∃ n : ℕ, 0 < n ∧ (n : k) • X ∈ O)
    (h : ∀ p : ℕ, p.Prime → Lc O p X) : X ∈ O := by
  classical
  obtain ⟨hn, hX⟩ := Nat.find_spec h0
  set n := Nat.find h0
  by_cases h1 : n = 1
  · rwa [h1, Nat.cast_one, one_smul] at hX
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨m, hm, hX'⟩ := h p hp
  have hg : ((n.gcd m : ℕ) : k) • X ∈ O := by
    have e : ((n.gcd m : ℕ) : k) • X = n.gcdA m • ((n : k) • X) + n.gcdB m • ((m : k) • X) := by
      rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, smul_smul, smul_smul,
        ← add_smul, ← Int.cast_natCast, Nat.gcd_eq_gcd_ab]
      congr 1; push_cast; ring
    rw [e]; exact add_mem (zsmul_mem hX _) (zsmul_mem hX' _)
  have hlt : n.gcd m < n := lt_of_le_of_ne (Nat.gcd_le_left _ hn) fun e =>
    hm (hpn.trans (e ▸ Nat.gcd_dvd_right n m))
  exact absurd ⟨Nat.gcd_pos_of_pos_left _ hn, hg⟩ (Nat.find_min h0 hlt)

/-- The normalizer of `O` localized at `p`. -/
def Nm (O : Submodule (𝓞 k) (Mat D k)) (p : ℕ) : Subgroup (Mat D k)ˣ where
  carrier := {g | ∀ X, Lc O p (cju g X) ↔ Lc O p X}
  one_mem' X := by simp [cju]
  mul_mem' ha hb X := by rw [cju_mul_left, ha, hb]
  inv_mem' {g} ha X := by
    change Lc O p (cju g⁻¹ X) ↔ _
    rw [← ha, cju_cju_inv]

theorem nm_of_mem (hp : p.Prime) {g : (Mat D k)ˣ} (h : ∀ X ∈ O, Lc O p (cju g X))
    (h' : ∀ X ∈ O, Lc O p (cju g⁻¹ X)) : g ∈ Nm O p := by
  have key : ∀ g : (Mat D k)ˣ, (∀ X ∈ O, Lc O p (cju g X)) → ∀ X, Lc O p X → Lc O p (cju g X) :=
    fun g h X ⟨m, hm, hX⟩ => Lc.of_smul hp hm (by rw [← cju_smul]; exact h _ hX)
  exact fun X => ⟨fun hX => by simpa [cju_inv_cju] using key _ h' _ hX, key g h X⟩

/-- Comparison of `O` with the integral matrices. -/
structure Cmp (O : Submodule (𝓞 k) (Mat D k)) (d e : ℕ) : Prop where
  pos : 0 < d
  pos' : 0 < e
  le : ∀ X ∈ O, (d : k) • X ∈ intMat k D
  ge : ∀ X ∈ intMat k D, (e : k) • X ∈ O

theorem exists_cmp (hO : O.FG) (hsp : Submodule.span k (O : Set (Mat D k)) = ⊤) :
    ∃ d e, Cmp O d e :=
  let ⟨d, hd, h⟩ := exists_nat_le hO span_intMat
  let ⟨e, he, h'⟩ := exists_nat_le fg_intMat hsp
  ⟨d, e, hd, he, h, h'⟩

namespace Cmp
variable {d e : ℕ} (C : Cmp O d e)
include C

theorem dk {w : Pm L} {X : Mat D k} (h : Lc O (rc w) X) : Dk w (-ord w (d : L)) X := by
  obtain ⟨m, hm, h⟩ := h
  have := dk_int (C.le _ h) w
  rwa [dk_smul_iff C.pos, dk_smul_iff (pos_of_ndvd hm), ord_nat_eq_zero hm, sub_zero,
    zero_sub] at this

theorem lc (hp : p.Prime) {X : Mat D k} (h : ∀ w : Pm L, rc w = p → Dk w (ord w (e : L)) X) :
    Lc O p X := by
  have he : (e : k) ≠ 0 := Nat.cast_ne_zero.2 C.pos'.ne'
  obtain ⟨m, hm, hX⟩ := exists_cop_den (L := L) hp (X := (e : k)⁻¹ • X) fun w hw => by
    have := h w hw
    rwa [← smul_inv_smul₀ he X, dk_smul_iff C.pos', sub_self] at this
  refine ⟨m, hm, ?_⟩
  have := C.ge _ hX
  rwa [smul_comm, smul_inv_smul₀ he] at this

theorem lc_of_dk (hp : p.Prime) (he : ¬ p ∣ e) {X : Mat D k}
    (h : ∀ w : Pm L, rc w = p → Dk w 0 X) : Lc O p X :=
  C.lc (L := L) hp fun w hw => by rw [ord_nat_eq_zero (hw ▸ he)]; exact h w hw

/-- Elements close to `1` above `p` normalize the localization. -/
theorem nm (hp : p.Prime) {g : (Mat D k)ˣ}
    (h : ∀ w : Pm L, rc w = p →
      Cg w (ord w (d : L) + ord w (e : L) + 1) (bc (algebraMap k L) g)) : g ∈ Nm O p := by
  have key : ∀ g : (Mat D k)ˣ, (∀ w : Pm L, rc w = p →
      Cg w (ord w (d : L) + ord w (e : L) + 1) (bc (algebraMap k L) g)) →
      ∀ X ∈ O, Lc O p (cju g X) := fun g h X hX => by
    have : Lc O p (cju g X - X) := C.lc (L := L) hp fun w hw => dk_sub' (by
      have h0 := ord_nat_nonneg w C.pos.ne'
      have h0' := ord_nat_nonneg w C.pos'.ne'
      have h1 := h w hw
      have h2 := h1.inv (by omega)
      have h3 : Dk w (-ord w (d : L)) X := C.dk (lc_of_mem (rc_prime w) hX)
      rw [cju_map]
      have h4 := (h1.mul' (Dm.mul' h3 (h2.dm (by omega)) (add_zero _).le)
        (l := ord w (e : L)) (by omega)).add (Dm.mul' h3 h2 (l := ord w (e : L)) (by omega))
      convert h4 using 1
      rw [cju]; noncomm_ring)
    simpa using this.add hp (lc_of_mem hp hX)
  refine nm_of_mem hp (key g h) (key g⁻¹ fun w hw => ?_)
  have h0 := ord_nat_nonneg w C.pos.ne'
  have h0' := ord_nat_nonneg w C.pos'.ne'
  rw [map_inv]; exact (h w hw).inv (by omega)

/-- Automorphisms normalizing a localization have bounded denominators. -/
theorem exists_bd_nm {c : Bracket D k} (hc : IsSemisimple c) :
    ∃ l : ℕ, ∀ (w : Pm L) (g : (Mat D k)ˣ), g ∈ autGroup c →
      g ∈ Nm O (rc w) → Dk w (-l) (g : Mat D k) := by
  obtain ⟨a, ha, h1⟩ := exists_nat_common (univ : Finset (Fin D))
    (P := fun n j => (n : k) • ad c (Pi.single j 1) ∈ O) (fun n m j => nat_smul_mem_mul O m)
    fun j _ => let ⟨n, hn, h⟩ := exists_nat_smul_mem_intMat (ad c (Pi.single j 1))
      ⟨e * n, Nat.mul_pos C.pos' hn, by rw [Nat.cast_mul, mul_smul]; exact C.ge _ h⟩
  obtain ⟨q, hq⟩ := exists_ord_le (L := L) (Nat.mul_pos ha C.pos)
  obtain ⟨l, hl⟩ := exists_bdm fun i => ad (c.map (algebraMap k L))
    (LevelTheory.Ad.dual (c.map (algebraMap k L)) i)
  refine ⟨q + l, fun w g hg hn i j => ?_⟩
  have h2 := C.dk ((hn _).2 (lc_of_mem (rc_prime w) (h1 j (mem_univ j))))
  rw [cju_smul, dk_smul_iff ha, ← ad_mulVec_cju hg] at h2
  have h3 : Dp w _ (lproj (c.map (algebraMap k L)) ((ad c ((g : Mat D k) *ᵥ Pi.single j 1)).map
      (algebraMap k L)) i) := (h2.mul (hl w i)).trace
  rw [lproj_map hc, LevelTheory.Ad.proj_ad hc] at h3
  simp only [Function.comp_apply, mulVec_single_one, col_apply] at h3
  have h5 := hq w
  rw [Nat.cast_mul, ord_mul (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 C.pos.ne')] at h5
  exact h3.mono (by push_cast; omega)

end Cmp

end Loc

/-! ### Congruences for units -/

section Un
variable {L : Type} [Field L] [NumberField L]

theorem dp_ou (w : Pm L) (u : Lˣ) : Dp w (ou w u) (u : L) := dp_self w _

/-- `x` is a unit congruent to `1` modulo `N` at every prime of `S`. -/
def unG (S : Set (Pm L)) (N : ℕ) : Subgroup Lˣ where
  carrier := {x | ∀ w ∈ S, ou w x = 0 ∧ Dp w (ord w (N : L)) ((x : L) - 1)}
  one_mem' w _ := ⟨ou_one, by simpa using dp_zero w _⟩
  mul_mem' {x y} hx hy w hw := by
    obtain ⟨a, b⟩ := hx w hw
    obtain ⟨a', b'⟩ := hy w hw
    refine ⟨by rw [ou_mul, a, a', add_zero], ?_⟩
    have := ((dp_ou w x).mul' b' (l := ord w (N : L)) (by omega)).add b
    convert this using 1; push_cast; ring
  inv_mem' {x} hx w hw := by
    obtain ⟨a, b⟩ := hx w hw
    have a' : ou w x⁻¹ = 0 := by rw [ou_inv, a, neg_zero]
    refine ⟨a', ?_⟩
    have := ((dp_ou w x⁻¹).mul' b (l := ord w (N : L)) (by omega)).neg
    convert this using 1
    rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]

/-- Some power of an integer is congruent to `1` modulo `N` wherever it is a unit. -/
theorem exists_pow_unG {a : 𝓞 L} (ha : a ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ n : ℕ, 0 < n ∧ Units.mk0 (a : L) (by simpa using ha) ^ n ∈
      unG {w | a ∉ w.asIdeal} N := by
  have : Finite (𝓞 L ⧸ Ideal.span {(N : 𝓞 L)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using hN.ne')
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ => Ideal.Quotient.mk (Ideal.span {(N : 𝓞 L)}) (a ^ n)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, j = i + (n + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e.symm)
  refine ⟨n + 1, n.succ_pos, fun w hw => ?_⟩
  have h0 : ord w (a : L) = 0 := ord_coe_eq_zero hw
  have ha' : (a : L) ≠ 0 := by simpa using ha
  refine ⟨by rw [ou, Units.val_pow_eq_pow_val, Units.val_mk0, ord_pow ha', h0, mul_zero], ?_⟩
  have hz' : (z : L) * N = (a : L) ^ i * ((a : L) ^ (n + 1) - 1) := by
    have := congrArg (algebraMap (𝓞 L) L) hz
    simp only [map_mul, map_sub, map_pow, map_natCast] at this
    change (z : L) * N = (a : L) ^ (i + (n + 1)) - (a : L) ^ i at this
    rw [this]; ring
  have h1 := (dp_coe w z).mul' (dp_self w (N : L)) (zero_add _).ge
  rw [hz', dp_mul_iff (pow_ne_zero _ ha'), ord_pow ha', h0, mul_zero, sub_zero] at h1
  simpa using h1

/-- An element of order one. -/
theorem exists_unif (w : Pm L) : ∃ u : Lˣ, ou w u = 1 := by
  obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
  have hx0 : x ≠ 0 := fun e => WithZero.exp_ne_zero (hx.symm.trans (by rw [e, map_zero]))
  exact ⟨Units.mk0 x hx0, ord_eq hx⟩

end Un

end

end Shared.Tor
