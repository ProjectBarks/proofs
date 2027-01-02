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

public import SuperApproximation.Affine.Vectors
public import SuperApproximation.Extraction.Lattices

/-!
# Extraction of vectors at one prime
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

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] {M : AffModel q₀ d Ω}

/-! ### Forms -/

/-- Integer vectors over `ℚ`. -/
def zq' {n : ℕ} (a : Fin n → ℤ) : QVec n := fun i => a i

theorem vp_zq' {n : ℕ} (a : Fin n → ℤ) : vp p (zq' a) = zv p a := by ext; simp [zq']

/-- The matrix part of `(y, v) ↦ a ⬝ᵥ (c v - y w)`. -/
def fmat {n : ℕ} (a w : Fin n → ℤ) : QMat n := Matrix.of fun i j => -((a i * w j : ℤ) : ℚ)

theorem form_fmat {n : ℕ} (a w : Fin n → ℤ) (c : ℤ) (y : QMat n) (v : QVec n) :
    form (fmat a w) (zq' (c • a)) y v = zq' a ⬝ᵥ ((c : ℚ) • v - y *ᵥ zq' w) := by
  rw [form, mform, dotProduct_sub, sub_eq_neg_add, dotProduct_smul]
  congr 1
  · simp only [fmat, of_apply, dotProduct, mulVec, mul_sum, ← sum_neg_distrib, zq']
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
  · simp only [dotProduct, zq', smul_eq_mul, mul_sum, Pi.smul_apply]
    exact sum_congr rfl fun i _ => by push_cast; ring

theorem form_smul {n : ℕ} (r : ℚ) (l : QMat n) (a : QVec n) (y : QMat n) (v : QVec n) :
    form (r • l) (r • a) y v = r * form l a y v := by
  simp only [form, mform, smul_dotProduct, smul_eq_mul, mul_add, mul_sum, Matrix.smul_apply,
    mul_assoc]

theorem form_int {n : ℕ} {l : QMat n} {a : QVec n} (hl : IntM l) (ha : IntV a) {y : QMat n}
    {v : QVec n} (hy : IntM y) (hv : IntV v) : (form l a y v).den = 1 := by
  have hmul : ∀ {x y : ℚ}, x.den = 1 → y.den = 1 → (x * y).den = 1 := fun hx hy => by
    rw [← num_cast hx, ← num_cast hy, ← Int.cast_mul]; rfl
  have hsum : ∀ (f : Fin n → ℚ), (∀ i, (f i).den = 1) → (∑ i, f i).den = 1 := fun f hf => by
    rw [sum_congr rfl fun i _ => (num_cast (hf i)).symm, ← Int.cast_sum]; rfl
  have h1 : (mform l y).den = 1 := hsum _ fun i => hsum _ fun j => hmul (hl i j) (hy i j)
  have h2 : (a ⬝ᵥ v).den = 1 := hsum (fun i => a i * v i) fun i => hmul (ha i) (hv i)
  rw [form, ← num_cast h1, ← num_cast h2, ← Int.cast_add]; rfl

/-- Normalizing an integral form at `p`. -/
theorem exists_prim {l : QMat M.n} {a : QVec M.n} (hl : IntM l) (ha : IntV a) {s : ℕ}
    {v₀ : QVec M.n} (hv₀ : IntV v₀) (h0 : ¬ ((p ^ (s + 1) : ℕ) : ℤ) ∣ (form l a 0 v₀).num) :
    ∃ j ≤ s, M.PrimForm p (((p : ℚ) ^ j)⁻¹ • l) (((p : ℚ) ^ j)⁻¹ • a) := by
  have hint : ∀ y ∈ M.W, (∀ i, (y i).den = 1) → (ambF l a y).den = 1 := fun y _ hy =>
    form_int hl ha (fun i j => hy (.inl (i, j))) fun i => hy (.inr (some i))
  set F := M.cW.form (ambF l a)
  have hF : ∀ y ∈ envF M.f, ∀ v, form l a y v =
      (fun j => (F j : ℚ)) ⬝ᵥ M.cW.co (amb y v 0) := fun y hy v =>
    M.cW.form_spec hint (y := amb y v 0) hy
  have hco : ∀ y ∈ envF M.f, IntM y → ∀ v, IntV v → IntV (M.cW.co (amb y v 0)) :=
    fun y hy hyi v hv => (M.cW.int _).2 (by
      rw [M.cW.emb_co (amb y v 0) hy]
      exact (amb_forall (P := fun x => x.den = 1)).2 ⟨hyi, hv, rfl⟩)
  have hval : ∀ y ∈ envF M.f, IntM y → ∀ v, IntV v → form l a y v =
      ((∑ i, F i * (M.cW.co (amb y v 0) i).num : ℤ) : ℚ) := fun y hy hyi v hv => by
    rw [hF y hy v, dotProduct]; push_cast
    exact sum_congr rfl fun i _ => by rw [num_cast (hco y hy hyi v hv i)]
  have hex : ∃ j, ¬ ∀ i, ((p ^ (j + 1) : ℕ) : ℤ) ∣ F i := ⟨s, fun h => h0 (by
    rw [hval 0 (zero_mem _) (fun _ _ => rfl) v₀ hv₀, Rat.num_intCast]
    exact dvd_sum fun i _ => (h i).mul_right _)⟩
  classical
  set j := Nat.find hex
  have hj : ∀ i, ((p ^ j : ℕ) : ℤ) ∣ F i := by
    rcases Nat.eq_zero_or_pos j with e | e
    · simp [e]
    · have := not_not.1 (Nat.find_min hex (show j - 1 < j by omega))
      rwa [Nat.sub_add_cancel e] at this
  have hpj : ((p : ℚ) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine ⟨j, Nat.find_min' hex fun h => h0 ?_, fun y hy hyi v hv => ?_, fun r hr hd => ?_⟩
  · rw [hval 0 (zero_mem _) (fun _ _ => rfl) v₀ hv₀, Rat.num_intCast]
    exact dvd_sum fun i _ => (h i).mul_right _
  · obtain ⟨z, hz⟩ := (dvd_sum fun i _ => (hj i).mul_right _ :
      ((p ^ j : ℕ) : ℤ) ∣ ∑ i, F i * (M.cW.co (amb y v 0) i).num)
    rw [form_smul, hval y hy hyi v hv, hz]
    push_cast
    rw [inv_mul_cancel_left₀ hpj]; rfl
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp.out).1 hd
    obtain ⟨i, hi⟩ := not_forall.1 (Nat.find_spec hex)
    obtain ⟨z, hz⟩ := hj i
    have hz' : ¬ (r : ℤ) ∣ z := fun h => hi (by
      change ((r ^ (j + 1) : ℕ) : ℤ) ∣ F i
      rw [hz, pow_succ, Nat.cast_mul]; exact mul_dvd_mul_left _ h)
    have hm := M.cW.emb_mem (Pi.single i 1)
    obtain ⟨h1, h2, -⟩ := (amb_forall (P := fun x => x.den = 1)).1 (show ∀ t, (amb (ambM _ (M.cW.emb (Pi.single i 1)))
      (ambV _ (M.cW.emb (Pi.single i 1))) (ambC _ (M.cW.emb (Pi.single i 1))) t).den = 1 by
        rw [amb_eta]; exact M.cW.int_single i)
    refine ⟨_, hm, h1, _, h2, ?_⟩
    have e : form l a (ambM _ (M.cW.emb (Pi.single i 1))) (ambV _ (M.cW.emb (Pi.single i 1))) =
        (F i : ℚ) := (num_cast (hint _ hm (M.cW.int_single i))).symm
    rw [form_smul, e, hz]
    push_cast
    rwa [inv_mul_cancel_left₀ hpj, Rat.num_intCast]

open Expansion (sint)
open Calculus.Ad (dvdS_iff_ds ds_pow_smul_iff)

theorem intV_zq' {n : ℕ} (a : Fin n → ℤ) : IntV (zq' a) := fun _ => rfl

theorem cast_zq'_dot {n : ℕ} (a : Fin n → ℤ) (x : QVec n) :
    ((zq' a ⬝ᵥ x : ℚ) : ℚ_[p]) = zv p a ⬝ᵥ vp p x := by
  simp [dotProduct, zq', vp]

theorem sint_form {n : ℕ} (a w : Fin n → ℤ) (c : ℤ) {y : QMat n} {v : QVec n}
    (hy : ∀ i j, y i j ∈ sint q₀) (hv : ∀ i, v i ∈ sint q₀) :
    form (fmat a w) (zq' (c • a)) y v ∈ sint q₀ := by
  rw [form_fmat]
  exact (sint q₀).sum_mem fun i _ => mul_mem (intCast_mem _ _) (sub_mem
    (mul_mem (intCast_mem _ _) (hv i)) ((sint q₀).sum_mem fun j _ =>
      mul_mem (hy i j) (intCast_mem _ _)))

/-- Dividing out a power of `p`. -/
theorem dvdS_div {x : ℚ} {j k : ℕ} (h : DvdS q₀ (p ^ (j + k)) x) :
    DvdS q₀ (p ^ k) (((p : ℚ) ^ j)⁻¹ * x) := by
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨y, hy, ?_⟩
  have : ((p : ℚ) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  push_cast; rw [pow_add]; field_simp

variable (M) in
/-- A linear form on `envF × V`. -/
abbrev Frm := QMat M.n × QVec M.n

/-- `g` is bad for the form `f` modulo `p ^ k`. -/
def Bad (k : ℕ) (f : Frm M) (g : gen Ω) : Prop := DvdS q₀ (p ^ k) (M.formG f.1 f.2 g - (0 : ℤ))

/-- The depth of the modules used in extraction. -/
def extT (k : ℕ) : ℕ := 19 * k

theorem ds_of_pw_dot {D s t : ℕ} {i : ℤ} {a x : PVec p D}
    (h : Ds i (a ⬝ᵥ pw p s • x)) (hi : s + t ≤ i) : Ds t (a ⬝ᵥ x) := by
  rw [dotProduct_smul, smul_eq_mul] at h
  exact (ds_pow_smul_iff s).1 (h.mono hi)

theorem ds_form_approx {D k : ℕ} {a w u v : PVec p D} {A : PMat p D} (ha : Dv 0 a) (hA : Dp 0 A)
    (hw : Dv (3 * k : ℕ) (pw p (2 * k) • u - w)) (h : Ds k (a ⬝ᵥ (v - A *ᵥ u))) :
    Ds (3 * k : ℕ) (a ⬝ᵥ (pw p (2 * k) • v - A *ᵥ w)) := by
  have h3 := (ds_pow (p := p) (2 * k)).mul h
  have h4 := ds_dot ha (dv_mv hA hw (k := (3 * k : ℕ)) (by omega)) (k := (3 * k : ℕ)) (by omega)
  have e : pw p (2 * k) • v - A *ᵥ w =
      pw p (2 * k) • (v - A *ᵥ u) + A *ᵥ (pw p (2 * k) • u - w) := by
    rw [smul_sub, mulVec_sub, mulVec_smul]; abel
  rw [e, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact (h3.mono (by push_cast; omega)).add h4

theorem cast_form (a w : Fin M.n → ℤ) (k : ℕ) (g : gen Ω) :
    ((form (fmat a w) (zq' (((p : ℤ) ^ k) • a)) (M.S g - 1) (M.v g) : ℚ) : ℚ_[p]) =
      zv p a ⬝ᵥ (pw p k • M.vP p g - (M.sP p g - 1) *ᵥ zv p w) := by
  rw [form_fmat, cast_zq'_dot, Calculus.Ad.vp_sub, Calculus.Ad.vp_smul, ← Calculus.Ad.tp_mulVec,
    vp_zq', map_sub, map_one]
  push_cast; rfl

theorem not_dvd_form {n : ℕ} {a w : Fin n → ℤ} {i : Fin n} (hi : ¬ (p : ℤ) ∣ a i) (k : ℕ) :
    ¬ ((p ^ (k + 1) : ℕ) : ℤ) ∣
      (form (fmat a w) (zq' (((p : ℤ) ^ k) • a)) 0 (zq' (Pi.single i 1))).num := by
  have e : zq' (Pi.single i (1 : ℤ)) = Pi.single i 1 := by
    ext b; by_cases h : b = i <;> simp [zq', h]
  rw [form_fmat, zero_mulVec, sub_zero, dotProduct_smul, smul_eq_mul, e, dotProduct_single,
    mul_one, zq', ← Int.cast_mul, Rat.num_intCast, pow_succ]
  push_cast
  exact fun h => hi ((mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))).1 h)

/-- The form detecting elements near a coboundary. -/
theorem exists_badForm (hq : ¬ p ∣ q₀) {N : AddSubgroup (PVec p M.n)} {k : ℕ}
    (hT : lat (extT k + 1 : ℕ) ≤ N) (hN : ¬ lat (extT k) ≤ N) {u : PVec p M.n}
    (hu : Dv 0 (pw p (2 * k) • u)) :
    ∃ f : Frm M, M.PrimForm p f.1 f.2 ∧ ∀ g, pw p (18 * k) • (M.vP p g - cob u g) ∈ N →
      Bad (p := p) k f g := by
  obtain ⟨a, ⟨i, hi⟩, ha⟩ := exists_sepForm hT hN
  obtain ⟨w, hw⟩ := exists_zv hu (3 * k)
  obtain ⟨j, hj, hprim⟩ := exists_prim (M := M) (p := p) (l := fmat a w)
    (a := zq' (((p : ℤ) ^ (2 * k)) • a))
    (fun _ _ => rfl) (intV_zq' _) (intV_zq' _) (not_dvd_form hi (2 * k))
  refine ⟨(_, _), hprim, fun g hg => ?_⟩
  have hA : Dp 0 (M.sP p g - 1) := (dp_sP hq g).sub Dp.one
  have h0 : Dv 0 (pw p (18 * k) • (M.vP p g - cob u g)) := by
    have : Dv 0 (pw p (2 * k) • (M.vP p g - cob u g)) := by
      rw [smul_sub, cob, ← mulVec_smul]
      exact (dv_pw' (dv_vP hq g) (by omega)).sub (dv_mv hA hu (by omega))
    rw [show 18 * k = 16 * k + 2 * k by ring, ← pw_smul_smul]
    exact dv_pw' this (by omega)
  have h1 : Ds k (zv p a ⬝ᵥ (M.vP p g - cob u g)) :=
    ds_of_pw_dot (ha _ hg h0) (by unfold extT; push_cast; omega)
  have h2 := ds_form_approx (dv_zv a) hA hw h1
  rw [← cast_form] at h2
  rw [Bad, Int.cast_zero, sub_zero, formG, form_smul]
  exact dvdS_div ((dvdS_iff_ds hq (sint_form a w _ (fun i j => sub_mem (M.σ_int g i j).1
    (one_sint i j)) (M.v_int g)) _).2 (h2.mono (by omega)))

/-! ### The subgroup of elements with vector in a module -/

variable (p) in
/-- The elements of `kH (p ^ m)` whose vector lies in `N`. -/
def vker (hq : ¬ p ∣ q₀) (m : ℕ) {N : AddSubgroup (PVec p M.n)} (hN : M.Stab p N) :
    Subgroup (gen Ω) where
  carrier := {g | M.KH p m g ∧ M.vP p g ∈ N}
  one_mem' := ⟨Subgroup.one_mem _, by rw [vP_one]; exact zero_mem _⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, by
    rw [vP_mul]; exact add_mem hg.2 (hN.sP hq g _ hh.2)⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by rw [vP_inv]; exact neg_mem (hN.sP hq _ _ hg.2)⟩

section Vker
variable {hq : ¬ p ∣ q₀} {m : ℕ} {N : AddSubgroup (PVec p M.n)} {hN : M.Stab p N} {g h : gen Ω}

theorem mem_vker : g ∈ vker p hq m hN ↔ M.KH p m g ∧ M.vP p g ∈ N := Iff.rfl

theorem vker_normal (hT : lat m ≤ N) : (vker p hq m hN).Normal := ⟨fun h hh g => by
  refine ⟨hh.1.conj hq g, ?_⟩
  rw [vP_conj]
  exact add_mem (hT (dv_mv (by simpa using ((hh.1.conj hq g).S hq).neg) (dv_vP hq g)
    (k := m) (by omega))) (hN.sP hq g _ hh.2)⟩

theorem vP_sub_of_vker (hh : g⁻¹ * h ∈ vker p hq m hN) :
    M.vP p h - M.vP p g ∈ N :=
  (coc_vP (H := ⊤) (N := N)).sub_of hN hq (Subgroup.mem_top g) (Subgroup.mem_top h) hh.2

theorem vP_pow_mem (hq : ¬ p ∣ q₀) (hN : M.Stab p N) (hT : lat m ≤ N) (hg : M.KH p m g) : M.vP p (g ^ p ^ m) ∈ N := by
  have := (coc_vP (H := ⊤) (N := N)).pow hN hq (Subgroup.mem_top g) (p ^ m)
  rw [← sub_add_cancel (M.vP p (g ^ p ^ m))]
  refine add_mem this (hT ?_)
  have h1 : Dp m ((∑ i ∈ range (p ^ m), M.sP p g ^ i) - pw p m • 1) := by
    have e : pw p m • (1 : PMat p M.n) = ∑ _i ∈ range (p ^ m), 1 := by
      rw [sum_const, card_range, pw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [e, ← sum_sub_distrib]
    exact Dp.sum fun i _ => by rw [← map_pow]; exact KH.S hq (pow_mem hg i)
  have h2 : Dp m (∑ i ∈ range (p ^ m), M.sP p g ^ i) := by
    simpa using h1.add (dp_pw' (k := m) Dp.one (j := m) (by omega))
  exact dv_mv h2 (dv_vP hq g) (by omega)

end Vker

/-- `u` is a section of `H / kH (p ^ m) → H / vker`. -/
structure LSec (H : Subgroup (gen Ω)) (hq : ¬ p ∣ q₀) (m : ℕ) {N : AddSubgroup (PVec p M.n)}
    (hN : M.Stab p N) (u : gen Ω → gen Ω) : Prop where
  mem : ∀ g ∈ H, u g ∈ H
  proj : ∀ g ∈ H, M.KH p m ((u g)⁻¹ * g)
  mul : ∀ g ∈ H, ∀ h ∈ H, (u g * u h)⁻¹ * u (g * h) ∈ vker p hq m hN
  ker : ∀ g ∈ H, M.KH p m g → u g ∈ vker p hq m hN

theorem LSec.cchart {G : Alg M} {κ l m : ℕ} {L : Loc G p κ} (C : Chart L l m) {hq : ¬ p ∣ q₀}
    {N : AddSubgroup (PVec p M.n)} {hN : M.Stab p N} {u : gen Ω → gen Ω}
    (S : LSec C.H hq m hN u) (hT : lat m ≤ N) : CChart C N fun g => M.vP p (u g) where
  st := hN
  coc g hg h hh := by
    have h1 := vP_sub_of_vker (S.mul g hg h hh)
    rw [vP_mul] at h1
    have h2 : Dv m (M.sP p (u g) *ᵥ M.vP p (u h) - M.sP p g *ᵥ M.vP p (u h)) := by
      have := dv_mv (dp_sP hq (u g)) (dv_act hq (S.proj g hg) (dv_vP hq (u h))) (k := m)
        (by omega)
      rw [mulVec_sub, mulVec_mulVec, ← map_mul, mul_inv_cancel_left] at this
      exact dv_symm this
    convert add_mem h1 (hT h2) using 1; abel
  bd g _ := lat_mem_sup (dv_vP hq _)
  van g hg hk := (S.ker g hg hk).2

theorem mem_of_cob {D k κ l : ℕ} {N : AddSubgroup (PVec p D)} {x : PVec p D}
    (hκ : 16 ≤ κ) (hk : 8 * κ ≤ k) (hl : l ≤ k) (hT : lat (extT k + 1 : ℕ) ≤ N)
    (h : pw p (4 * (4 * k) + 2 * κ) • x ∈
      divN k N ⊔ lat (5 * ((4 * k : ℕ) : ℤ) - l - 4 * κ)) : pw p (18 * k) • x ∈ N := by
  obtain ⟨y, hy, hy'⟩ := mem_sup_lat.1 h
  have h1 : pw p k • pw p (4 * (4 * k) + 2 * κ) • x ∈ N := by
    have := add_mem (hT (dv_pw' (k := k) hy' (j := (extT k + 1 : ℕ))
      (by unfold extT; push_cast; omega))) (mem_divN.1 hy)
    rwa [← smul_add, sub_add_cancel] at this
  rw [pw_smul_smul] at h1
  exact pw_mem_mono (by omega) h1

theorem vP_sub_of_def {hq : ¬ p ∣ q₀} {m : ℕ} {N : AddSubgroup (PVec p M.n)} {hN : M.Stab p N}
    (hT : lat m ≤ N) {g s v : gen Ω} (hs : s⁻¹ * v ∈ vker p hq m hN)
    (hd : g * s⁻¹ ∈ vker p hq m hN) : M.vP p g - M.vP p v ∈ N := by
  have h3 := (coc_vP (H := ⊤) (N := N)).mul_inv (Subgroup.mem_top g) (Subgroup.mem_top s)
  have h4 : M.vP p g - M.vP p s ∈ N := by
    have := hT (dv_act hq hd.1 (dv_vP hq s))
    convert add_mem (sub_mem hd.2 h3) this using 1; abel
  convert sub_mem h4 (vP_sub_of_vker hs) using 1; abel

/-- The form attached to a local section. -/
theorem LSec.exists_form {G : Alg M} {κ l m k : ℕ} {L : Loc G p κ} (C : Chart L l m)
    {hq : ¬ p ∣ q₀} {N : AddSubgroup (PVec p M.n)}
    {hN' : M.Stab p (divN k N)} {u : gen Ω → gen Ω} (S : LSec C.H hq m hN' u)
    (hk : 8 * κ ≤ k) (hl : l ≤ k) (hm : 20 * k ≤ m)
    (hT : lat (extT k + 1 : ℕ) ≤ N) (hA : ¬ lat (extT k) ≤ N) :
    ∃ f : Frm M, M.PrimForm p f.1 f.2 ∧ ∀ g ∈ C.H, ∀ s : gen Ω,
      s⁻¹ * u g ∈ vker p hq m hN' → g * s⁻¹ ∈ vker p hq m hN' → Bad (p := p) k f g := by
  have h16 := L.hκ
  have hT' : lat m ≤ divN k N := fun x hx => mem_divN.2 (hT (dv_pw' (mem_lat.1 hx)
    (by unfold extT; push_cast; omega)))
  obtain ⟨w, hw, he⟩ := (S.cchart C hT').exists_cob (4 * k) (by omega) (by omega) (by omega)
  obtain ⟨f, hf, hf'⟩ := exists_badForm hq hT hA (u := w) (dv_pw' hw (by push_cast; omega))
  refine ⟨f, hf, fun g hg s hs hd => hf' g ?_⟩
  have h5 := add_mem (mem_of_cob h16 hk hl hT (he g hg))
    (pw_mem_mono (k' := 18 * k) (by omega) (mem_divN.1 (vP_sub_of_def hT' hs hd)))
  rwa [← smul_add, add_comm, sub_add_sub_cancel] at h5

/-! ### The state at one prime -/

variable (p) in
/-- The module generated by the seeds. -/
def extN (k : ℕ) {t : ℕ} (u : Fin t → gen Ω) : AddSubgroup (PVec p M.n) :=
  genMod (fun j => M.vP p (u j)) (extT k + 1 : ℕ)

variable {k t : ℕ} {u : Fin t → gen Ω}

theorem lat_le_extN : lat (extT k + 1 : ℕ) ≤ extN (M := M) p k u := lat_le_genMod

theorem lat_le_divN_extN : lat (extT k + 1 : ℕ) ≤ divN k (extN (M := M) p k u) := fun _ hx =>
  mem_divN.2 (lat_le_extN (dv_pw' (mem_lat.1 hx) (by omega)))

theorem extN_le_cons (g : gen Ω) : extN (M := M) p k u ≤ extN p k (Fin.cons g u) :=
  genMod_le stab_genMod lat_le_genMod fun j =>
    mem_genMod_self (M := M) (w := fun j => M.vP p ((Fin.cons g u : Fin t.succ → gen Ω) j))
      (T := (extT k + 1 : ℕ)) j.succ

theorem mem_extN_cons (g : gen Ω) : M.vP p g ∈ extN p k (Fin.cons g u) :=
  mem_genMod_self (M := M) (w := fun j => M.vP p ((Fin.cons g u : Fin t.succ → gen Ω) j))
    (T := (extT k + 1 : ℕ)) 0

/-- Nakayama for generated modules. -/
theorem lat_le_genMod_of {ι : Type*} [Fintype ι] {w : ι → PVec p M.n} {s : ℕ}
    (h : lat s ≤ genMod w (s + 1 : ℕ)) (T : ℕ) : lat s ≤ genMod w T :=
  nakayama (T := T) lat_le_genMod fun x hx => by
    obtain ⟨A, hA, hx⟩ := h hx
    exact mem_sup_lat.2 ⟨_, sum_mem_genMod hA, hx⟩

/-- The residue of an integral vector. -/
def resOf {D : ℕ} (T : ℕ) (x : PVec p D) : Fin D → ZMod (p ^ T) :=
  Classical.epsilon fun r => res p T r = QuotientAddGroup.mk x


theorem res_resOf (T : ℕ) {D : ℕ} {x : PVec p D} (hx : Dv 0 x) :
    res p T (resOf T x) = QuotientAddGroup.mk x := Classical.epsilon_spec (exists_res T hx)

theorem resOf_mem {D T : ℕ} {N : AddSubgroup (PVec p D)} (hT : lat T ≤ N) {x : PVec p D}
    (hx : Dv 0 x) : resOf T x ∈ img N T ↔ x ∈ N := mem_img hT (res_resOf T hx)

theorem resOf_eq {D T : ℕ} {x : PVec p D} {r : Fin D → ZMod (p ^ T)} (hx : Dv 0 x)
    (h : res p T r = QuotientAddGroup.mk x) : resOf T x = r :=
  res_inj T ((res_resOf T hx).trans h.symm)

/-- The vector of a product of deep elements. -/
theorem vP_prod_sub (hq : ¬ p ∣ q₀) {m n : ℕ} (f : Fin n → gen Ω) (hf : ∀ j, M.KH p m (f j)) :
    Dv m (M.vP p (List.ofFn f).prod - ∑ j, M.vP p (f j)) :=
  (IsV.prod hq f (fun j => M.vP p (f j)) fun j => ⟨hf j, by rw [sub_self]; exact Dv.zero _⟩).2

theorem resOf_prod (hq : ¬ p ∣ q₀) {m T n : ℕ} (hTm : T ≤ m) (f : Fin n → gen Ω)
    (hf : ∀ j, M.KH p m (f j)) (b : Fin n → Bool) :
    resOf T (M.vP p (List.ofFn fun j => if b j then f j else 1).prod) =
      ∑ j, if b j then resOf T (M.vP p (f j)) else 0 := by
  refine resOf_eq (dv_vP hq _) ?_
  rw [map_sum, eq_comm, ← sub_eq_zero]
  have e : ∑ j, res p T (if b j then resOf T (M.vP p (f j)) else 0) =
      QuotientAddGroup.mk (∑ j, M.vP p (if b j then f j else 1)) := by
    rw [← QuotientAddGroup.mk'_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · exact res_resOf T (dv_vP hq _)
    · rw [map_zero, vP_one, map_zero]
  rw [e, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact (vP_prod_sub hq _ fun j => by split_ifs; exacts [hf j, Subgroup.one_mem _]).mono
    (by omega)

/-- Powers deepen. -/
theorem kh_ppow (hq : ¬ p ∣ q₀) {g : gen Ω} (hg : M.KH p 16 g) (n : ℕ) :
    M.KH p (n + 16) (g ^ p ^ n) := by
  rw [KH_iff hq]
  have e : ∀ {D : ℕ} (x : PMat p D), Dp 16 x → Dp (n + 16 : ℕ) (((p ^ n : ℕ) : ℚ_[p]) • x) :=
    fun x hx => by rw [Nat.cast_pow]; exact dp_pw' hx (by push_cast; omega)
  refine ⟨Calculus.Ad.dpG_of_lgP (b := (n + 16 : ℕ)) (by omega) ((hg.G hq).two.pow (by omega) _) ?_, ?_⟩
  · rw [Calculus.Ad.lgP_pow (hg.G hq).two]; exact e _ (Calculus.Ad.dp_lgP (by omega) (hg.G hq))
  · rw [map_pow, ← pexp_fx hq hg, Calculus.pexp_pow ((dp_fx hq le_rfl hg).mono (by omega)), ← Nat.cast_smul_eq_nsmul ℚ_[p]]
    exact Calculus.dp_pexp (a := (n + 16 : ℕ)) (by omega) (e _ (dp_fx hq le_rfl hg))

end

end Shared
