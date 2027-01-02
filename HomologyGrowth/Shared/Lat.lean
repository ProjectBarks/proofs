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

public import HomologyGrowth.Defs

@[expose] public section

/-!
# Lattices, `S`-integers and congruence conditions

Tools for showing that a power of an element of `G(F)` lies in an `S`-arithmetic subgroup.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NumberField IsDedekindDomain HomologyGrowth
open scoped Matrix

namespace Shared

/-- The inclusion of the ring of integers. -/
abbrev oi {E : Type} [Field E] (e : 𝓞 E) : E := algebraMap (𝓞 E) E e

section Supp

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinPlace F)}

theorem suppIn_one : SuppIn S (1 : 𝓞 F) :=
  ⟨one_ne_zero, fun v hv ↦ absurd ((Ideal.eq_top_iff_one _).2 hv) v.isPrime.ne_top⟩

theorem SuppIn.mul' {a b : 𝓞 F} (ha : SuppIn S a) (hb : SuppIn S b) : SuppIn S (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun v hv ↦ (v.isPrime.mem_or_mem hv).elim (ha.2 v) (hb.2 v)⟩

theorem SuppIn.pow' {a : 𝓞 F} (ha : SuppIn S a) (k : ℕ) : SuppIn S (a ^ k) :=
  ⟨pow_ne_zero k ha.1, fun v hv ↦ ha.2 v (v.isPrime.mem_of_pow_mem k hv)⟩

end Supp

section Denom

variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]

/-- Every element of a number field has a natural multiple that is integral. -/
theorem exists_nat_integral (c : F) : ∃ n : ℕ, n ≠ 0 ∧ ∃ a : 𝓞 F, oi a = n * c := by
  obtain ⟨y, hy, hint⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.2
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · refine ⟨⟨_, hint⟩, ?_⟩
    change y • c = _
    rw [zsmul_eq_mul]; congr 1
    conv_lhs => rw [h]
    simp
  · refine ⟨⟨_, hint.neg⟩, ?_⟩
    change -(y • c) = _
    rw [zsmul_eq_mul, ← neg_mul]; congr 1
    conv_lhs => rw [h]
    simp

theorem smul_int_mem (L : Submodule (𝓞 F) V) (a : 𝓞 F) {x : V} (hx : x ∈ L) :
    oi a • x ∈ L := by
  rw [algebraMap_smul]; exact L.smul_mem a hx

theorem nsmul_eq_f (n : ℕ) (x : V) : n • x = (n : F) • x := (Nat.cast_smul_eq_nsmul F n x).symm

/-- Some natural multiple of each vector lies in a spanning submodule. -/
theorem exists_nsmul_mem {L : Submodule (𝓞 F) V} (hL : Submodule.span F (L : Set V) = ⊤)
    (x : V) : ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ L := by
  have hx : x ∈ Submodule.span F (L : Set V) := hL ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
    rw [smul_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem hx m
    · rw [mul_smul]; exact nsmul_mem hy n
  | smul c x _ hx =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, a, ha⟩ := exists_nat_integral c
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    have := smul_int_mem L a hx
    rw [ha, nsmul_eq_f (F := F), smul_smul] at this
    rw [nsmul_eq_f (F := F), smul_smul]
    convert this using 2
    push_cast; ring

/-- A common denominator for a finite set. -/
theorem exists_nsmul_mem_finset {L : Submodule (𝓞 F) V}
    (hL : Submodule.span F (L : Set V) = ⊤) (t : Finset V) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ t, n • x ∈ L := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x t _ ih =>
    obtain ⟨n, hn, ht⟩ := ih
    obtain ⟨m, hm, hx⟩ := exists_nsmul_mem hL x
    refine ⟨n * m, mul_ne_zero hn hm, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_smul]; exact nsmul_mem hx n
    · rw [mul_comm, mul_smul]; exact nsmul_mem (ht y hy) m

/-- A common denominator for the image of a finitely generated module under a map. -/
theorem exists_nsmul_map_mem {L : Submodule (𝓞 F) V}
    (hL : Submodule.span F (L : Set V) = ⊤) {M : Submodule (𝓞 F) V} (hM : M.FG)
    (f : V →ₗ[F] V) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ M, n • f x ∈ L := by
  obtain ⟨t, rfl⟩ := hM
  classical
  obtain ⟨n, hn, ht⟩ := exists_nsmul_mem_finset hL (t.image f)
  refine ⟨n, hn, fun x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact ht _ (Finset.mem_image_of_mem f hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact L.add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul F a x]
    rw [map_smul, smul_comm]; exact smul_int_mem L a hx

/-- A common denominator for `e • f x`, `e` integral in an extension `E`. -/
theorem exists_nsmul_smul_map_mem {E : Type} [Field E] [NumberField E] [Algebra F E]
    [Module E V] [IsScalarTower F E V] {L : Submodule (𝓞 F) V}
    (hL : Submodule.span F (L : Set V) = ⊤) (hM : L.FG) (f : V →ₗ[F] V) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (e : 𝓞 E), ∀ x ∈ L, n • (oi e • f x) ∈ L := by
  classical
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 E)).FG)
  choose d hd hdt using fun e : 𝓞 E ↦ exists_nsmul_map_mem hL hM
    (((DistribSMul.toLinearMap E V (oi e)).restrictScalars F) ∘ₗ f)
  refine ⟨∏ e ∈ t, d e, Finset.prod_ne_zero_iff.2 fun e _ ↦ hd e, fun e x hx ↦ ?_⟩
  have he : e ∈ Submodule.span ℤ (t : Set (𝓞 E)) := ht ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d he
    rw [hc, mul_comm, mul_smul]; exact nsmul_mem (hdt e x hx) c
  | zero => simp
  | add e e' _ _ h1 h2 =>
    rw [oi, map_add, add_smul, smul_add]; exact L.add_mem h1 h2
  | smul c e _ h =>
    have : oi (c • e) = c • oi e := map_zsmul (algebraMap (𝓞 E) E) c e
    rw [this, smul_assoc, smul_comm]; exact zsmul_mem h c

end Denom

/-! ### Elements integral away from `s` -/

section Loc

variable {E : Type} [Field E] [NumberField E] (s : E)

/-- `c ∈ O_E[1/s]`. -/
def InLoc (c : E) : Prop := ∃ k : ℕ, IsIntegral ℤ (s ^ k * c)

variable {s}

theorem InLoc.of_int {c : E} (h : IsIntegral ℤ c) : InLoc s c := ⟨0, by simpa using h⟩

theorem InLoc.mul {c d : E} (hc : InLoc s c) (hd : InLoc s d) : InLoc s (c * d) := by
  obtain ⟨k, hc⟩ := hc
  obtain ⟨l, hd⟩ := hd
  exact ⟨k + l, by convert hc.mul hd using 1; ring⟩

theorem InLoc.pow {c : E} (hc : InLoc s c) (k : ℕ) : InLoc s (c ^ k) := by
  obtain ⟨l, hc⟩ := hc
  exact ⟨l * k, by convert hc.pow k using 1; ring⟩

theorem InLoc.add (hs : IsIntegral ℤ s) {c d : E} (hc : InLoc s c) (hd : InLoc s d) :
    InLoc s (c + d) := by
  obtain ⟨k, hc⟩ := hc
  obtain ⟨l, hd⟩ := hd
  exact ⟨k + l, by convert ((hs.pow l).mul hc).add ((hs.pow k).mul hd) using 1; ring⟩

theorem InLoc.sub (hs : IsIntegral ℤ s) {c d : E} (hc : InLoc s c) (hd : InLoc s d) :
    InLoc s (c - d) := by
  obtain ⟨l, hd⟩ := hd
  rw [sub_eq_add_neg]
  exact hc.add hs ⟨l, by rw [mul_neg]; exact hd.neg⟩

theorem exists_lt_map_eq {α : Type} [Finite α] (f : ℕ → α) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨i, j, h', h⟩
  · exact ⟨j, i, h', h.symm⟩

theorem isIntegral_oi (e : 𝓞 E) : IsIntegral ℤ (oi e) := e.2

/-- Some power of a unit of `O_E[1/s]` is congruent to `1` modulo `n`. -/
theorem exists_pow_congr_one (s₀ : 𝓞 E) (hs : s₀ ≠ 0) {z : E} (hz : InLoc (oi s₀) z)
    (hz' : InLoc (oi s₀) z⁻¹) (hz0 : z ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ k, 0 < k ∧ InLoc (oi s₀) ((z ^ k - 1) / n) := by
  have hsi := isIntegral_oi s₀
  set s := oi s₀ with hsdef
  have hs0 : s ≠ 0 := by simpa [hsdef] using hs
  have hn0 : (n : E) ≠ 0 := by exact_mod_cast hn
  let I : Ideal (𝓞 E) := Ideal.span {(n : 𝓞 E)}
  have : Finite (𝓞 E ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (by simpa [I] using hn)
  let π := Ideal.Quotient.mk I
  have hdiv : ∀ a b : 𝓞 E, π a = π b → IsIntegral ℤ ((oi a - oi b) / n) := by
    intro a b h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
    have : oi a - oi b = n * oi c := by simpa using congrArg (algebraMap (𝓞 E) E) hc
    rw [this, mul_div_cancel_left₀ _ hn0]; exact isIntegral_oi c
  obtain ⟨N, M, hNM, hst⟩ := exists_lt_map_eq fun i ↦ Set.range fun r : 𝓞 E ⧸ I ↦ π s₀ ^ i * r
  have hstep : ∀ r : 𝓞 E ⧸ I, ∃ r', π s₀ ^ N * r = π s₀ ^ (N + 1) * r' := by
    intro r
    obtain ⟨r', hr'⟩ : π s₀ ^ N * r ∈ Set.range fun r : 𝓞 E ⧸ I ↦ π s₀ ^ M * r :=
      hst ▸ ⟨r, rfl⟩
    refine ⟨π s₀ ^ (M - (N + 1)) * r', ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hNM]; exact hr'.symm
  have hiter : ∀ m (r : 𝓞 E ⧸ I), ∃ r', π s₀ ^ N * r = π s₀ ^ (N + m) * r' := by
    intro m
    induction m with
    | zero => exact fun r ↦ ⟨r, rfl⟩
    | succ m ih =>
      intro r
      obtain ⟨r1, h1⟩ := ih r
      obtain ⟨r2, h2⟩ := hstep r1
      refine ⟨r2, ?_⟩
      rw [h1, show N + (m + 1) = m + (N + 1) by ring, pow_add _ m, mul_assoc, ← h2]; ring
  have hrep : ∀ c : E, InLoc s c → ∃ e' : 𝓞 E, InLoc s ((c - oi e' / s ^ N) / n) := by
    rintro c ⟨k, hk⟩
    let e : 𝓞 E := ⟨_, hk⟩
    have he : oi e = s ^ k * c := rfl
    obtain ⟨r, hr⟩ := hiter k (π s₀ ^ N * π e)
    obtain ⟨e', rfl⟩ := Ideal.Quotient.mk_surjective r
    have hd := hdiv (s₀ ^ (N + N) * e) (s₀ ^ (N + k) * e') (by
      simp only [map_mul, map_pow]; rw [← hr]; ring)
    have h1 : oi (s₀ ^ (N + N) * e) = s ^ (N + N) * oi e := by simp [hsdef]
    have h2 : oi (s₀ ^ (N + k) * e') = s ^ (N + k) * oi e' := by simp [hsdef]
    rw [h1, h2, he] at hd
    refine ⟨e', N + (N + k), ?_⟩
    have : s ^ (N + (N + k)) * ((c - oi e' / s ^ N) / n) =
        (s ^ (N + N) * (s ^ k * c) - s ^ (N + k) * oi e') / n := by
      field_simp
      ring
    rwa [this]
  choose e he using fun i : ℕ ↦ hrep (z ^ i) (hz.pow i)
  obtain ⟨i, j, hij, heq⟩ := exists_lt_map_eq fun i ↦ π (e i)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨k + 1, k.succ_pos, ?_⟩
  have h1 : InLoc s ((oi (e (i + k + 1)) / s ^ N - oi (e i) / s ^ N) / n) :=
    ⟨N, by
    have := hdiv _ _ heq.symm
    rwa [show s ^ N * ((oi (e (i + k + 1)) / s ^ N - oi (e i) / s ^ N) / n) =
      (oi (e (i + k + 1)) - oi (e i)) / n by field_simp]⟩
  have h2 := ((he (i + k + 1)).sub hsi (he i)).add hsi h1
  convert h2.mul (hz'.pow i) using 1
  rw [inv_pow]; field_simp; ring

end Loc

/-! ### The localized lattice -/

section LS

variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D] {m : ℕ}
  {S : Finset (FinPlace F)} {L : Submodule (𝓞 F) (Fin m → D)}

theorem inLS_of_mem {x : Fin m → D} (hx : x ∈ L) : InLS S L x :=
  ⟨1, suppIn_one, by simpa using hx⟩

theorem inLS_add {x y : Fin m → D} (hx : InLS S L x) (hy : InLS S L y) : InLS S L (x + y) := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  refine ⟨a * b, SuppIn.mul' ha hb, ?_⟩
  have := L.add_mem (smul_int_mem L b hx) (smul_int_mem L a hy)
  rw [smul_smul, smul_smul, mul_comm (oi b)] at this
  rw [smul_add]; simpa using this

theorem inLS_of_smul {a : 𝓞 F} (ha : SuppIn S a) {x : Fin m → D}
    (hx : InLS S L (oi a • x)) : InLS S L x := by
  obtain ⟨b, hb, hx⟩ := hx
  exact ⟨b * a, SuppIn.mul' hb ha, by rw [smul_smul] at hx; simpa using hx⟩

theorem inLS_map (f : (Fin m → D) →ₗ[F] (Fin m → D)) (hf : ∀ x ∈ L, InLS S L (f x))
    {x : Fin m → D} (hx : InLS S L x) : InLS S L (f x) := by
  obtain ⟨a, ha, hx⟩ := hx
  exact inLS_of_smul ha (by rw [← map_smul]; exact hf _ hx)

/-- If `c ∈ n O_E[1/s]` and `n O_E f(L) ⊆ L`, then `c f(L) ⊆ L_S`. -/
theorem inLS_smul_of_inLoc {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E D]
    [IsScalarTower F E D]
    {s : 𝓞 F} (hs : SuppIn S s) {n : ℕ} (hn : n ≠ 0) {f : (Fin m → D) → (Fin m → D)}
    (hf : ∀ (e : 𝓞 E), ∀ x ∈ L, n • (oi e • f x) ∈ L) {c : E}
    (hc : InLoc (algebraMap F E (oi s)) (c / n)) {x : Fin m → D} (hx : x ∈ L) :
    InLS S L (c • f x) := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨s ^ k, SuppIn.pow' hs k, ?_⟩
  have hn0 : (n : E) ≠ 0 := by exact_mod_cast hn
  have h := hf ⟨_, hk⟩ x hx
  change n • ((algebraMap F E (oi s) ^ k * (c / n)) • f x) ∈ L at h
  rw [← Nat.cast_smul_eq_nsmul E, smul_smul] at h
  rw [← algebraMap_smul E, smul_smul]
  convert h using 2
  push_cast; field_simp

end LS

/-- A power of an element of a commensurable subgroup lies in the subgroup. -/
theorem exists_pow_mem_of_commensurable {Γ : Type} [Group Γ] {H K : Subgroup Γ}
    (h : H.Commensurable K) {g : Γ} (hg : g ∈ K) : ∃ k, 0 < k ∧ g ^ k ∈ H := by
  have := h.1
  obtain ⟨k, hk, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero (H := H) (K := K)) hg
  exact ⟨k, hk, hmem.1⟩

theorem not_isOfFinOrder_pow {Γ : Type} [Monoid Γ] {g : Γ} (hg : ¬ IsOfFinOrder g) {k : ℕ}
    (hk : 0 < k) : ¬ IsOfFinOrder (g ^ k) := fun h ↦ by
  obtain ⟨l, hl, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact hg (isOfFinOrder_iff_pow_eq_one.2 ⟨k * l, Nat.mul_pos hk hl, by rw [pow_mul, h]⟩)

end Shared

namespace Shared

/-- If `c ≡ 1` modulo `n` in `O_E[1/s]`, so do all powers of `c` and of `c⁻¹`. -/
theorem congr_one_pow {E : Type} [Field E] [NumberField E] {s : E} (hs : IsIntegral ℤ s)
    {c : E} {n : ℕ} (hc : InLoc s c) (hc' : InLoc s c⁻¹) (hc0 : c ≠ 0)
    (h : InLoc s ((c - 1) / n)) (k : ℕ) :
    InLoc s ((c ^ k - 1) / n) ∧ InLoc s (((c ^ k)⁻¹ - 1) / n) := by
  have h1 : InLoc s ((c ^ k - 1) / n) := by
    induction k with
    | zero => exact .of_int (by simpa using isIntegral_zero)
    | succ k ih =>
      have := (ih.mul hc).add hs h
      rwa [show (c ^ k - 1) / n * c + (c - 1) / n = (c ^ (k + 1) - 1) / n by ring] at this
  refine ⟨h1, ?_⟩
  have := ((InLoc.of_int (s := s) (isIntegral_zero (R := ℤ) (B := E))).sub hs h1).mul (hc'.pow k)
  rwa [show (0 - (c ^ k - 1) / n) * c⁻¹ ^ k = ((c ^ k)⁻¹ - 1) / n by
    rw [inv_pow]; field_simp; ring] at this

end Shared
