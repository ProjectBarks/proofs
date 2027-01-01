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

public import GapLabelling.Shared.Cob

@[expose] public section

section
/-!
# Consequences of the laws of a cobordism group

`chg C n` is `n • C.eps`, which depends only on the parity of `n`. Over a fixed base `(x, c)`
the map `v ↦ C.T x c v - chg C (u0 x c)` extends to a homomorphism `stepHom C x c` on `Λ`
(`exists_stepHom`), which gives the expansion formula `T_expand`. When `x` and `y` are
independent on one line, `lad C i x y` is the homomorphism `v ↦ C.T x v y`, zero on the line.
-/

noncomputable section

namespace GapLabelling.Arith.CobAlg

open GapLabelling.Shared Finset

/-! ### Extending a map additive off a subgroup -/

section Extend

variable {A Q : Type*} [AddCommGroup A] [AddCommGroup Q]

/-- Some vector `w` has `v + w ∉ H` for every `v` in a given finite set. -/
lemma exists_avoid (H : AddSubgroup A) {f : A} (hf : ∀ n : ℤ, n • f ∈ H → n = 0)
    (S : Finset A) : ∃ w : A, ∀ v ∈ S, v + w ∉ H := by
  classical
  have hfin : ∀ v : A, {t : ℤ | v + t • f ∈ H}.Finite := fun v =>
    Set.Subsingleton.finite fun s hs t ht => by
      have : (s - t) • f ∈ H := by
        have := H.sub_mem hs ht
        rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
      exact sub_eq_zero.1 (hf _ this)
  obtain ⟨t, ht⟩ := (S.finite_toSet.biUnion fun v _ => hfin v).exists_notMem
  exact ⟨t • f, fun v hv h => ht (Set.mem_biUnion hv h)⟩

/-- A map that is additive on triples outside a subgroup of infinite index extends to a
homomorphism. -/
theorem exists_hom_of_add_off (H : AddSubgroup A) {f : A} (hf : ∀ n : ℤ, n • f ∈ H → n = 0)
    (ψ : A → Q) (hψ : ∀ a b, a ∉ H → b ∉ H → a + b ∉ H → ψ (a + b) = ψ a + ψ b) :
    ∃ Ψ : A →+ Q, ∀ v, v ∉ H → Ψ v = ψ v := by
  classical
  have av : ∀ S : Finset A, ∃ w : A, ∀ v ∈ S, v + w ∉ H := exists_avoid H hf
  have good : ∀ v : A, ∃ w, w ∉ H ∧ v + w ∉ H := fun v => by
    obtain ⟨w, hw⟩ := av {0, v}
    exact ⟨w, by simpa using hw 0 (by simp), hw v (by simp)⟩
  -- two choices of `w` agree
  have agree₁ : ∀ v w w', w ∉ H → v + w ∉ H → w' ∉ H → v + w' ∉ H → v + w + w' ∉ H →
      ψ (v + w) - ψ w = ψ (v + w') - ψ w' := by
    intro v w w' h1 h2 h3 h4 h5
    have e1 := hψ _ _ h2 h3 h5
    have e2 : ψ (v + w + w') = ψ (v + w') + ψ w := by
      rw [add_right_comm] at h5 ⊢; exact hψ _ _ h4 h1 h5
    rw [sub_eq_sub_iff_add_eq_add, ← e1, e2]
  have agree : ∀ v w w', w ∉ H → v + w ∉ H → w' ∉ H → v + w' ∉ H →
      ψ (v + w) - ψ w = ψ (v + w') - ψ w' := by
    intro v w w' h1 h2 h3 h4
    obtain ⟨z, hz⟩ := av {0, v, v + w, v + w'}
    have z0 : z ∉ H := by simpa using hz 0 (by simp)
    have z1 := hz v (by simp)
    rw [agree₁ v w z h1 h2 z0 z1 (hz _ (by simp)), agree₁ v w' z h3 h4 z0 z1 (hz _ (by simp))]
  let Ψ : A → Q := fun v => ψ (v + (good v).choose) - ψ (good v).choose
  have key : ∀ v w, w ∉ H → v + w ∉ H → Ψ v = ψ (v + w) - ψ w := fun v w h1 h2 =>
    agree v _ w (good v).choose_spec.1 (good v).choose_spec.2 h1 h2
  refine ⟨AddMonoidHom.mk' Ψ fun u v => ?_, fun v hv => ?_⟩
  · obtain ⟨w, hw⟩ := av {0, v, u + v}
    have w0 : w ∉ H := by simpa using hw 0 (by simp)
    have w1 := hw v (by simp)
    have w2 := hw (u + v) (by simp)
    rw [key _ w w0 w2, key v w w0 w1, key u (v + w) w1 (by rwa [← add_assoc]), add_assoc]
    abel
  · show Ψ v = ψ v
    obtain ⟨w, w0, w1⟩ := good v
    rw [key v w w0 w1, hψ v w hv w0 w1, add_sub_cancel_right]

end Extend

/-! ### Dependence -/

/-- Integer multiple of a lattice vector. -/
def zm (n : ℤ) (g : Lam) : Lam := n • g

lemma zm_def (n : ℤ) (g : Lam) : zm n g = n • g := rfl

lemma zm_add (m n : ℤ) (g : Lam) : zm (m + n) g = zm m g + zm n g := add_smul _ _ _
lemma zm_sub (m n : ℤ) (g : Lam) : zm (m - n) g = zm m g - zm n g := sub_smul _ _ _
lemma zm_mul (m n : ℤ) (g : Lam) : zm (m * n) g = zm m (zm n g) := mul_smul _ _ _
lemma zm_add_right (n : ℤ) (g h : Lam) : zm n (g + h) = zm n g + zm n h := smul_add _ _ _
lemma zm_neg (n : ℤ) (g : Lam) : zm (-n) g = -zm n g := neg_smul _ _
lemma zm_neg_right (n : ℤ) (g : Lam) : zm n (-g) = -zm n g := smul_neg _ _
@[simp] lemma zm_zero (g : Lam) : zm 0 g = 0 := zero_smul _ _
@[simp] lemma zm_one (g : Lam) : zm 1 g = g := one_smul _ _
@[simp] lemma zm_zero_right (n : ℤ) : zm n 0 = 0 := smul_zero _

lemma dep_iff {x c v : Lam} : Dep x c v ↔ ∃ n a b : ℤ, n ≠ 0 ∧ zm n v = zm a x + zm b c :=
  Iff.rfl

lemma indep_iff {x y : Lam} : Indep x y ↔ ∀ m n : ℤ, zm m x + zm n y = 0 → m = 0 ∧ n = 0 :=
  Iff.rfl

lemma dep_left (x c : Lam) : Dep x c x := dep_iff.2 ⟨1, 1, 0, one_ne_zero, by simp⟩
lemma dep_right (x c : Lam) : Dep x c c := dep_iff.2 ⟨1, 0, 1, one_ne_zero, by simp⟩

lemma dep_swap {x c v : Lam} : Dep x c v ↔ Dep c x v :=
  ⟨fun ⟨k, a, b, hk, e⟩ => ⟨k, b, a, hk, by rw [e, add_comm]⟩,
   fun ⟨k, a, b, hk, e⟩ => ⟨k, b, a, hk, by rw [e, add_comm]⟩⟩

/-- The rational span of `x` and `c` in `Λ`. -/
def depSub (x c : Lam) : AddSubgroup Lam where
  carrier := {v | Dep x c v}
  zero_mem' := dep_iff.2 ⟨1, 0, 0, one_ne_zero, by simp⟩
  add_mem' := by
    rintro u v ⟨n, a, b, hn, hu⟩ ⟨m, a', b', hm, hv⟩
    change zm n u = zm a x + zm b c at hu
    change zm m v = zm a' x + zm b' c at hv
    refine dep_iff.2 ⟨n * m, m * a + n * a', m * b + n * b', mul_ne_zero hn hm, ?_⟩
    rw [zm_add_right, mul_comm n m, zm_mul, hu, mul_comm m n, zm_mul, hv, zm_add, zm_add,
      zm_mul, zm_mul, zm_mul, zm_mul, zm_add_right, zm_add_right]
    abel
  neg_mem' := by
    rintro u ⟨n, a, b, hn, hu⟩
    change zm n u = zm a x + zm b c at hu
    exact dep_iff.2 ⟨n, -a, -b, hn, by rw [zm_neg_right, hu, zm_neg, zm_neg, neg_add]⟩

@[simp] lemma mem_depSub {x c v : Lam} : v ∈ depSub x c ↔ Dep x c v := Iff.rfl

lemma dep_add_iff {x c u v : Lam} (hu : Dep x c u) : Dep x c (u + v) ↔ Dep x c v :=
  (depSub x c).add_mem_cancel_left hu

lemma dep_add_iff' {x c u v : Lam} (hv : Dep x c v) : Dep x c (u + v) ↔ Dep x c u :=
  (depSub x c).add_mem_cancel_right hv

lemma dep_neg_iff {x c v : Lam} : Dep x c (-v) ↔ Dep x c v := (depSub x c).neg_mem_iff

lemma dep_of_zm {x c v : Lam} {k : ℤ} (hk : k ≠ 0) (h : Dep x c (zm k v)) : Dep x c v := by
  obtain ⟨n, a, b, hn, e⟩ := dep_iff.1 h
  exact dep_iff.2 ⟨n * k, a, b, mul_ne_zero hn hk, by rw [zm_mul, e]⟩

/-- Two integer vectors in `ℤ³` have a common nonzero integer normal. -/
lemma exists_normal (p q r p' q' r' : ℤ) : ∃ α β γ : ℤ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧
    α * p + β * q + γ * r = 0 ∧ α * p' + β * q' + γ * r' = 0 := by
  -- a normal to one vector
  have one : ∀ p q r : ℤ, ∃ α β γ : ℤ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ α * p + β * q + γ * r = 0 := by
    intro p q r
    by_cases h : p = 0 ∧ q = 0
    · exact ⟨1, 0, 0, by simp, by simp [h.1]⟩
    · exact ⟨q, -p, 0, by omega, by ring⟩
  by_cases h : q * r' - r * q' = 0 ∧ r * p' - p * r' = 0 ∧ p * q' - q * p' = 0
  · obtain ⟨h1, h2, h3⟩ := h
    by_cases h0 : p = 0 ∧ q = 0 ∧ r = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h0
      obtain ⟨α, β, γ, hne, e⟩ := one p' q' r'
      exact ⟨α, β, γ, hne, by ring, e⟩
    obtain ⟨α, β, γ, hne, e⟩ := one p q r
    refine ⟨α, β, γ, hne, e, ?_⟩
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · have hr : r ≠ 0 := by omega
        apply mul_left_cancel₀ hr
        linear_combination r' * e + α * h2 - β * h1
      · apply mul_left_cancel₀ hq
        linear_combination q' * e - α * h3 + γ * h1
    · apply mul_left_cancel₀ hp
      linear_combination p' * e + β * h3 - γ * h2
  · exact ⟨q * r' - r * q', r * p' - p * r', p * q' - q * p', by tauto, by ring, by ring⟩

/-- Some vector lies outside the rational span of any two vectors. -/
lemma exists_not_dep (x c : Lam) : ∃ f : Lam, ¬ Dep x c f := by
  obtain ⟨α, β, γ, hne, e, e'⟩ := exists_normal (x.1 0) (x.1 1) (x.1 2) (c.1 0) (c.1 1) (c.1 2)
  refine ⟨(![α, β, γ, 0, 0, 0], 0), ?_⟩
  rintro ⟨n, a, b, hn, h⟩
  have h0 : n * α = a * x.1 0 + b * c.1 0 := congrArg (fun g : Lam => g.1 0) h
  have h1 : n * β = a * x.1 1 + b * c.1 1 := congrArg (fun g : Lam => g.1 1) h
  have h2 : n * γ = a * x.1 2 + b * c.1 2 := congrArg (fun g : Lam => g.1 2) h
  have : n * (α * α + β * β + γ * γ) = 0 := by
    linear_combination α * h0 + β * h1 + γ * h2 + a * e + b * e'
  have := (mul_eq_zero.1 this).resolve_left hn
  rcases hne with hne | hne | hne <;>
    nlinarith [mul_self_pos.2 hne, mul_self_nonneg α, mul_self_nonneg β, mul_self_nonneg γ]

/-! ### The charge -/

variable (C : Cob)

/-- `n • C.eps`. -/
def chg : ℤ →+ C.Q := zmultiplesHom C.Q C.eps

lemma chg_apply (n : ℤ) : chg C n = n • C.eps := rfl

@[simp] lemma chg_one : chg C 1 = C.eps := one_smul _ _

lemma eps_add_eps (q : C.Q) : C.eps + (C.eps + q) = q := by rw [← add_assoc, C.eps_add_self, zero_add]

@[simp] lemma neg_eps : -C.eps = C.eps := neg_eq_of_add_eq_zero_left C.eps_add_self

lemma chg_two_mul (n : ℤ) : chg C (2 * n) = 0 := by
  rw [two_mul, map_add, chg_apply, ← smul_add, C.eps_add_self, smul_zero]

@[simp] lemma neg_chg (n : ℤ) : -chg C n = chg C n := by
  rw [neg_eq_iff_add_eq_zero, ← map_add, ← two_mul, chg_two_mul]

lemma chg_emod (n : ℤ) : chg C (n % 2) = chg C n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n 2]
  rw [map_add, chg_two_mul, add_zero]

lemma chg_congr {m n : ℤ} (h : (m : ZMod 2) = n) : chg C m = chg C n := by
  rw [← chg_emod C m, ← chg_emod C n]
  congr 1
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).1 h

lemma chg_of_odd {n : ℤ} (h : n % 2 = 1) : chg C n = C.eps := by rw [← chg_emod, h, chg_one]

/-! ### Expansion over a fixed base -/

/-- The charge `u0 x c • eps` of the base `(x, c)`. -/
def baseChg (x c : Lam) : C.Q := chg C (u0 x c)

variable {C}

lemma T_shift {x c y : Lam} (h : IsPath x c y) (m n : ℤ) :
    C.T x c (y + zm m x + zm n c) = C.T x c y := C.shift x c y m n h

lemma T_swap {x u v : Lam} (h : IsPath x u v) (h' : IsPath x v u) : C.T x u v = -C.T x v u :=
  eq_neg_of_add_eq_zero_left (C.swap x u v h h')

/-- Over a fixed base, `v ↦ T x c v - baseChg` extends to a homomorphism vanishing on `x`
and `c`. -/
theorem exists_stepHom {x c : Lam} (hb : IsBase x c) :
    ∃ Ψ : Lam →+ C.Q, Ψ x = 0 ∧ Ψ c = 0 ∧ ∀ v, ¬ Dep x c v → Ψ v = C.T x c v - baseChg C x c := by
  obtain ⟨f, hf⟩ := exists_not_dep x c
  obtain ⟨Ψ, hΨ⟩ := exists_hom_of_add_off (depSub x c) (f := f)
    (fun n hn => by_contra fun h0 => hf (dep_of_zm h0 hn))
    (fun v => C.T x c v - baseChg C x c) (fun a b ha hb' hab => by
      rw [C.pants x c a b ⟨hb, ha⟩ ⟨hb, hb'⟩ ⟨hb, hab⟩, baseChg, chg_apply]
      have : u0 x c • C.eps = -(u0 x c • C.eps) := (neg_chg C _).symm
      nth_rewrite 1 [this]; abel)
  have hfx : ¬ Dep x c (f + zm 1 x + zm 0 c) := by
    rw [zm_zero, add_zero, zm_one, dep_add_iff' (dep_left x c)]; exact hf
  have hfc : ¬ Dep x c (f + zm 0 x + zm 1 c) := by
    rw [zm_zero, add_zero, zm_one, dep_add_iff' (dep_right x c)]; exact hf
  refine ⟨Ψ, ?_, ?_, hΨ⟩
  · have := hΨ _ hfx
    rw [T_shift ⟨hb, hf⟩, ← hΨ f hf] at this
    simpa using this
  · have := hΨ _ hfc
    rw [T_shift ⟨hb, hf⟩, ← hΨ f hf] at this
    simpa using this

variable (C) in
open Classical in
/-- The homomorphism of `exists_stepHom`; zero when `(x, c)` is not a base. -/
def stepHom (x c : Lam) : Lam →+ C.Q :=
  if hb : IsBase x c then (exists_stepHom (C := C) hb).choose else 0

lemma stepHom_spec {x c : Lam} (hb : IsBase x c) :
    stepHom C x c x = 0 ∧ stepHom C x c c = 0 ∧
      ∀ v, ¬ Dep x c v → stepHom C x c v = C.T x c v - baseChg C x c := by
  rw [stepHom, dite_eq_left hb]; exact (exists_stepHom (C := C) hb).choose_spec

lemma stepHom_left {x c : Lam} (hb : IsBase x c) : stepHom C x c x = 0 := (stepHom_spec hb).1

lemma stepHom_right {x c : Lam} (hb : IsBase x c) : stepHom C x c c = 0 := (stepHom_spec hb).2.1

lemma stepHom_apply {x c v : Lam} (hb : IsBase x c) (hv : ¬ Dep x c v) :
    stepHom C x c v = C.T x c v - baseChg C x c := (stepHom_spec hb).2.2 v hv

lemma T_eq_stepHom {x c v : Lam} (h : IsPath x c v) :
    C.T x c v = stepHom C x c v + baseChg C x c := by
  rw [stepHom_apply h.1 h.2, sub_add_cancel]

lemma map_zm {Q : Type*} [AddCommGroup Q] (Ψ : Lam →+ Q) (n : ℤ) (g : Lam) :
    Ψ (zm n g) = n • Ψ g := map_zsmul Ψ n g

/-- Expansion of `T x c v` for `v = ∑ l ∈ s, w l • f l`. Each `f l` with nonzero weight is
either killed by `stepHom` (when `l ∈ Z`) or lies outside the rational span of the base. -/
theorem T_expand {ι : Type*} [DecidableEq ι] {x c v : Lam} (hv : IsPath x c v)
    (s Z : Finset ι) (w : ι → ℤ) (f : ι → Lam) (hsum : v = ∑ l ∈ s, zm (w l) (f l))
    (hZ : ∀ l ∈ s, l ∈ Z → stepHom C x c (f l) = 0)
    (hf : ∀ l ∈ s, l ∉ Z → w l ≠ 0 → ¬ Dep x c (f l)) :
    C.T x c v = ∑ l ∈ s, (if l ∈ Z then 0 else w l • C.T x c (f l)) +
      chg C ((1 - ∑ l ∈ s, if l ∈ Z then 0 else w l) * u0 x c) := by
  rw [T_eq_stepHom hv]
  rw [hsum]
  rw [map_sum]
  have : ∀ l ∈ s, stepHom C x c (zm (w l) (f l)) =
      (if l ∈ Z then 0 else w l • C.T x c (f l)) -
        chg C ((if l ∈ Z then 0 else w l) * u0 x c) := by
    intro l hl
    rw [map_zm]
    split_ifs with h
    · simp [hZ l hl h]
    · by_cases hw : w l = 0
      · simp [hw]
      · rw [stepHom_apply hv.1 (hf l hl h hw), smul_sub, baseChg, ← map_zsmul, smul_eq_mul]
  rw [sum_congr rfl this, sum_sub_distrib, ← map_sum, ← sum_mul, baseChg, sub_mul, one_mul,
    map_sub]
  abel

/-! ### Ladders -/

/-- `ℓ_i` as a homomorphism. -/
def ellHom (i : Fin 9) : Lam →+ Ord := AddMonoidHom.mk' (ell i) (ell_add i)

@[simp] lemma ellHom_apply (i : Fin 9) (g : Lam) : ellHom i g = ell i g := rfl

lemma ell_zm (i : Fin 9) (n : ℤ) (g : Lam) : ell i (zm n g) = n • ell i g :=
  map_zsmul (ellHom i) n g

lemma ord_eq_zero_of_smul {n : ℤ} {a : Ord} (h : n • a = 0) : n = 0 ∨ a = 0 := by
  have := congrArg emb h
  simpa only [emb_smul, emb_zero, mul_eq_zero, Int.cast_eq_zero, emb_eq_zero_iff] using this

lemma indep_ne_left {x y : Lam} (h : Indep x y) : x ≠ 0 := by
  rintro rfl
  simpa using indep_iff.1 h 1 0 (by simp)

lemma indep_ne_right {x y : Lam} (h : Indep x y) : y ≠ 0 := by
  rintro rfl
  simpa using indep_iff.1 h 0 1 (by simp)

/-- For `x ≠ 0` on a line of family `i` and `v` off that line, `(x, v)` is a base. -/
lemma isBase_of_ell {i : Fin 9} {x v : Lam} (hx : ell i x = 0) (hx0 : x ≠ 0)
    (hv : ell i v ≠ 0) : IsBase x v := by
  refine ⟨fun h => ?_, i, hx⟩
  have h := congrArg emb h
  have hx' := congrArg emb hx
  have hv' : emb (ell i v) ≠ 0 := by simpa using hv
  simp only [emb_odet, emb_zero, ell, emb_add, emb_mul] at h hx' hv'
  -- `det(x, v) • nrm i = ℓ(v) • (x₂, -x₁)` up to sign
  have k1 : emb (ell i v) * emb x.1 = 0 := by
    simp only [ell, emb_add, emb_mul]
    linear_combination emb v.1 * hx' + emb (nrm i).2 * h
  have k2 : emb (ell i v) * emb x.2 = 0 := by
    simp only [ell, emb_add, emb_mul]
    linear_combination emb v.2 * hx' - emb (nrm i).1 * h
  simp only [ell, emb_add, emb_mul, mul_eq_zero, hv', false_or, emb_eq_zero_iff] at k1 k2
  exact hx0 (Prod.ext k1 k2)

lemma isBase_swap {x c : Lam} (h : IsBase x c) {j : Fin 9} (hc : ell j c = 0) : IsBase c x := by
  refine ⟨fun e => h.1 (emb_injective ?_), j, hc⟩
  have := congrArg emb e
  simp only [emb_odet, emb_zero] at this ⊢
  linarith

/-- A vector on the line of `x`, independent of `x`, is outside the span of `x` and any `v`
off the line. -/
lemma not_dep_of_ell {i : Fin 9} {x y v : Lam} (hx : ell i x = 0) (hy : ell i y = 0)
    (hxy : Indep x y) (hv : ell i v ≠ 0) : ¬ Dep x v y := by
  rintro ⟨n, a, b, hn, e⟩
  change zm n y = zm a x + zm b v at e
  have := congrArg (ell i) e
  rw [ell_zm, ell_add, ell_zm, ell_zm, hx, hy, smul_zero, smul_zero, zero_add, eq_comm] at this
  obtain rfl := (ord_eq_zero_of_smul this).resolve_right hv
  exact hn (indep_iff.1 hxy (-a) n (by rw [e, zm_neg]; simp)).2

variable (C) in
/-- `v ↦ T x v y`, zero for `v` on the line of family `i`. -/
def lad {i : Fin 9} {x y : Lam} (hx : ell i x = 0) (hy : ell i y = 0) (hxy : Indep x y) :
    Lam →+ C.Q :=
  AddMonoidHom.mk' (fun v => if ell i v = 0 then 0 else C.T x v y) (C.ladder i x y · · hx hy hxy)

section Lad

variable {i : Fin 9} {x y : Lam} (hx : ell i x = 0) (hy : ell i y = 0) (hxy : Indep x y)

lemma lad_of_eq {v : Lam} (hv : ell i v = 0) : lad C hx hy hxy v = 0 := ite_eq_left hv

lemma lad_of_ne {v : Lam} (hv : ell i v ≠ 0) : lad C hx hy hxy v = C.T x v y := ite_eq_right hv

lemma exists_ell_ne (i : Fin 9) : ∃ v, ell i v ≠ 0 := by
  by_cases h : ell i (oone, 0) = 0
  · refine ⟨(0, oone), fun h' => ?_⟩
    have : ∀ i : Fin 9, ell i (oone, 0) ≠ 0 ∨ ell i (0, oone) ≠ 0 := by decide +kernel
    exact (this i).elim (· h) (· h')
  · exact ⟨_, h⟩

/-- The ladder homomorphism kills the step `y`. -/
lemma lad_self : lad C hx hy hxy y = 0 := by
  obtain ⟨v, hv⟩ := exists_ell_ne i
  have hx0 := indep_ne_left hxy
  have hvy : ell i (v + y) ≠ 0 := by rwa [ell_add, hy, add_zero]
  have h1 : ¬ Dep x v (v + y) := by
    rw [dep_add_iff (dep_right x v)]; exact not_dep_of_ell hx hy hxy hv
  have h2 : ¬ Dep x (v + y) v := by
    intro h
    apply not_dep_of_ell hx hy hxy hvy
    have := (depSub x (v + y)).sub_mem (dep_right x (v + y)) h
    simpa using this
  have b1 := isBase_of_ell hx hx0 hv
  have b2 := isBase_of_ell hx hx0 hvy
  have e := C.swap x v (v + y) ⟨b1, h1⟩ ⟨b2, h2⟩
  have e1 : C.T x v (v + y) = C.T x v y := by
    have := T_shift (C := C) ⟨b1, not_dep_of_ell hx hy hxy hv⟩ 0 1
    rwa [zm_zero, add_zero, zm_one, add_comm] at this
  have e2 : C.T x (v + y) v = -C.T x (v + y) y := by
    have hy2 := not_dep_of_ell hx hy hxy hvy
    have hn : ¬ Dep x (v + y) (-y) := by rwa [dep_neg_iff]
    have := T_shift (C := C) ⟨b2, hn⟩ 0 1
    rw [zm_zero, add_zero, zm_one, show -y + (v + y) = v by abel, C.neg x _ y ⟨b2, hy2⟩] at this
    exact this
  rw [e1, e2, ← lad_of_ne hx hy hxy hv, ← lad_of_ne hx hy hxy hvy, map_add] at e
  simpa using e

end Lad

end GapLabelling.Arith.CobAlg
end
end
