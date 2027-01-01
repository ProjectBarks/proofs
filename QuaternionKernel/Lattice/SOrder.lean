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

public import QuaternionKernel.Lattice.Reduce
public import QuaternionKernel.Algebra.Order

/-!
# `S`-orders satisfy the hypotheses of reduction
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Lattice

open NumberField Module QuaternionKernel.Algebra

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

theorem mem_range_β {x : Q K a b} : x ∈ (β a b).range ↔ x ∈ std (𝓞 K) a b :=
  ⟨fun ⟨z, hz⟩ i => hz ▸ ⟨⟨_, isIntegral_coord_β z i⟩, rfl⟩,
    fun h => exists_β fun i => let ⟨r, hr⟩ := h i; hr ▸ r.2⟩

/-- A nonzero algebraic integer divides a positive natural number. -/
theorem exists_nat_multiple {r : 𝓞 K} (hr : r ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ t : 𝓞 K, (m : 𝓞 K) = t * r := by
  refine ⟨Ideal.absNorm (Ideal.span {r}), ?_, ?_⟩
  · rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {r}))
    exact ⟨t, ht.symm⟩

/-- A natural common denominator between two lattices. -/
theorem exists_nat_le {L M : Submodule (𝓞 K) (Q K a b)} (hL : IsLat L) (hM : M.FG) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x ∈ M, (m : K) • x ∈ L := by
  obtain ⟨r, hr, h⟩ := hL.exists_smul_le hM
  obtain ⟨m, hm, t, ht⟩ := exists_nat_multiple (r := r) (by rintro rfl; simp at hr)
  refine ⟨m, hm, fun x hx => ?_⟩
  have := L.smul_mem t (h (smul_mem_scale _ hx))
  rwa [rsmul, smul_smul, ← map_mul, ← ht, map_natCast] at this

theorem isLat_of_isOrder {O : Submodule (𝓞 K) (Q K a b)} (hO : QuaternionKernel.IsOrder O) : IsLat O :=
  ⟨hO.fg, full_of_span hO.span⟩

theorem exists_nat_sandwich {O : Submodule (𝓞 K) (Q K a b)} (hO : IsLat O) :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ x ∈ std (𝓞 K) a b, (m : K) • x ∈ O) ∧
      ∀ x ∈ O, (m : K) • x ∈ std (𝓞 K) a b := by
  obtain ⟨m, hm, h⟩ := exists_nat_le hO fg_std
  obtain ⟨n, hn, h'⟩ := exists_nat_le isLat_std hO.fg
  refine ⟨m * n, mul_ne_zero hm hn, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Nat.cast_mul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (h x hx) n
  · rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (h' x hx) m

theorem star_mem_std {x : Q K a b} (hx : x ∈ std (𝓞 K) a b) : star x ∈ std (𝓞 K) a b := by
  obtain ⟨h0, h1, h2, h3⟩ := forall_coord.1 (mem_std.1 hx)
  exact forall_coord.2 ⟨by simpa using h0, h1.neg, h2.neg, h3.neg⟩

variable {O : Submodule (𝓞 K) (Q K a b)} {W : Set (Place K)}

theorem inOS_of_mem {x : Q K a b} (hx : x ∈ O) : InOS O W x :=
  ⟨1, supp_one, by rwa [one_smul]⟩

theorem inOS_add {x y : Q K a b} (hx : InOS O W x) (hy : InOS O W y) : InOS O W (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  exact add_mem (by rw [mul_comm, mul_smul]; exact O.smul_mem _ hx)
    (by rw [mul_smul]; exact O.smul_mem _ hy)

theorem inOS_neg {x : Q K a b} (hx : InOS O W x) : InOS O W (-x) :=
  let ⟨s, hs, h⟩ := hx; ⟨s, hs, by rw [smul_neg]; exact neg_mem h⟩

theorem supp_pow {s : 𝓞 K} (hs : Supp W s) (n : ℕ) : Supp W (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact supp_one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

variable (W) in
/-- The elements `x` with `x` and `star x` in `O_W`. -/
def sring (hO : QuaternionKernel.IsOrder O) : Subring (Q K a b) where
  carrier := {x | InOS O W x ∧ InOS O W (star x)}
  mul_mem' hx hy := ⟨hx.1.mul hO hy.1, by rw [star_mul]; exact hy.2.mul hO hx.2⟩
  one_mem' := ⟨inOS_of_mem hO.one_mem, by rw [star_one]; exact inOS_of_mem hO.one_mem⟩
  add_mem' hx hy := ⟨inOS_add hx.1 hy.1, by rw [star_add]; exact inOS_add hx.2 hy.2⟩
  zero_mem' := ⟨inOS_of_mem O.zero_mem, by rw [star_zero]; exact inOS_of_mem O.zero_mem⟩
  neg_mem' hx := ⟨inOS_neg hx.1, by rw [star_neg]; exact inOS_neg hx.2⟩

/-- `s^j (1 - s u) ∈ (M)` for some `j`, `u`. -/
theorem exists_pow_mul_sub (s : 𝓞 K) {M : ℕ} (hM : M ≠ 0) :
    ∃ (j : ℕ) (u w : 𝓞 K), s ^ j * (1 - s * u) = M * w := by
  have hne : Ideal.span {(M : 𝓞 K)} ≠ ⊥ := by simpa using hM
  have : Finite (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hne
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite
    fun j : ℕ => Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (s ^ j)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at e
  obtain ⟨w, hw⟩ := e
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact ⟨i, s ^ l, w, by rw [← hw]; ring⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact ⟨j, s ^ l, -w, by rw [mul_neg, ← hw]; ring⟩

/-- Every element of `O_W` is congruent modulo `M O_W` to an element of `O`. -/
theorem exists_approx_sorder {M : ℕ} (hM : M ≠ 0) {s : 𝓞 K} (hs : Supp W s) :
    ∃ u : 𝓞 K, ∀ x : Q K a b, s • x ∈ O → (u * s) • x ∈ O ∧
      ∃ w, InOS O W w ∧ x - (u * s) • x = (M : K) • w := by
  obtain ⟨j, u, w, h⟩ := exists_pow_mul_sub s hM
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨u, fun x hx => ⟨by rw [mul_smul]; exact O.smul_mem _ hx, (M : K)⁻¹ • (x - (u * s) • x),
    ⟨s ^ (j + 1), supp_pow hs _, ?_⟩, (smul_inv_smul₀ hMK _).symm⟩⟩
  have e : s ^ (j + 1) • (x - (u * s) • x) = (M : K) • (w • s • x) := by
    have e1 : s ^ (j + 1) - s ^ (j + 1) * (u * s) = (M : 𝓞 K) * (w * s) := by
      linear_combination s * h
    rw [smul_sub, smul_smul, ← sub_smul, e1, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul]
  rw [smul_comm, e, inv_smul_smul₀ hMK]
  exact O.smul_mem _ hx

/-- A finite colouring of `O` separating classes modulo `M O`. -/
theorem exists_col_order (hO : IsLat O) {M : ℕ} (hM : M ≠ 0) :
    ∃ (C : Type) (_ : Finite C) (col : Q K a b → C), ∀ x ∈ O, ∀ y ∈ O, col x = col y →
      ∃ w ∈ O, star w ∈ O ∧ x - y = (M : K) • w := by
  classical
  obtain ⟨m, hm, h1, h2⟩ := exists_nat_sandwich hO
  have : NeZero (m * m * M) := ⟨by positivity⟩
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
  let f : Q K a b → Idx K → ℤ := fun x =>
    if h : ∃ z, β a b z = (m : K) • x then h.choose else 0
  have hf : ∀ x ∈ O, β a b (f x) = (m : K) • x := fun x hx => by
    have h : ∃ z, β a b z = (m : K) • x := mem_range_β.2 (h2 x hx)
    simp only [f, dite_eq_left h]; exact h.choose_spec
  refine ⟨Idx K → ZMod (m * m * M), inferInstance, fun x p => f x p, fun x hx y hy e => ?_⟩
  have hd : ∀ p, ∃ c, f x p - f y p = ((m * m * M : ℕ) : ℤ) * c := fun p =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e p).symm
  choose c hc using hd
  have hc' : β a b c ∈ std (𝓞 K) a b := mem_range_β.1 ⟨c, rfl⟩
  refine ⟨(m : K) • β a b c, h1 _ hc', by rw [star_smul']; exact h1 _ (star_mem_std hc'),
    smul_right_injective _ hmK ?_⟩
  have e2 : f x - f y = ((m * m * M : ℕ) : ℤ) • c := funext hc
  have e3 := congrArg (β a b) e2
  rw [map_sub, hf x hx, hf y hy, map_zsmul, ← Int.cast_smul_eq_zsmul K] at e3
  change (m : K) • (x - y) = (m : K) • (M : K) • (m : K) • β a b c
  rw [smul_sub, e3, smul_smul, smul_smul]
  congr 1; push_cast; ring

variable (W) in
/-- The `S`-order attached to an order and a set of finite places. -/
def mkOrd (hA : Aniso a b) (hO : QuaternionKernel.IsOrder O) : Ord a b where
  div x hx h := hx (hA x h)
  R := sring W hO
  star_mem x hx := ⟨hx.2, by rw [star_star]; exact hx.1⟩
  den x := by
    obtain ⟨m, hm, h, -⟩ := exists_nat_sandwich (isLat_of_isOrder hO)
    obtain ⟨n, hn, h'⟩ := exists_common_den Finset.univ
      (fun i n => IsIntegral ℤ ((n : K) * coord x i)) (fun _ _ n h => nat_mul_integral h n)
      fun i _ => exists_nat_integral _
    have hs : (n : K) • x ∈ std (𝓞 K) a b := fun i => by
      rw [coord_smul]; exact ⟨⟨_, h' i (Finset.mem_univ _)⟩, rfl⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    rw [Nat.cast_mul, mul_smul]
    exact ⟨inOS_of_mem (h _ hs), by rw [star_smul']; exact inOS_of_mem (h _ (star_mem_std hs))⟩
  fin M hM := by
    classical
    obtain ⟨C, _, col, hcol⟩ := exists_col_order (isLat_of_isOrder hO) hM
    have happ : ∀ x : Q K a b, ∃ y, x ∈ sring W hO → y ∈ O ∧
        ∃ w ∈ sring W hO, x - y = (M : K) • w := fun x => by
      by_cases hx : x ∈ sring W hO
      · obtain ⟨⟨s, hs, h1⟩, ⟨t, ht, h2⟩⟩ := hx
        obtain ⟨u, hu⟩ := exists_approx_sorder (O := O) hM (hs.mul ht)
        obtain ⟨hy, w, hw, e⟩ := hu x (by rw [mul_comm, mul_smul]; exact O.smul_mem _ h1)
        obtain ⟨-, w', hw', e'⟩ := hu (star x) (by rw [mul_smul]; exact O.smul_mem _ h2)
        have : w' = star w := smul_right_injective _ (Nat.cast_ne_zero.2 hM : (M : K) ≠ 0) (by
          change (M : K) • w' = (M : K) • star w
          rw [← e', ← star_smul', ← e, star_sub, ← algebraMap_smul K (u * (s * t)),
            ← algebraMap_smul K (u * (s * t)), star_smul'])
        exact ⟨_, fun _ => ⟨hy, w, ⟨hw, this ▸ hw'⟩, e⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose y hy using happ
    let := Fintype.ofFinite C
    refine ⟨Fintype.card C, fun x => Fintype.equivFin C (col (y x)), fun x hx x' hx' e => ?_⟩
    obtain ⟨h1, w, hw, e1⟩ := hy x hx
    obtain ⟨h2, w', hw', e2⟩ := hy x' hx'
    obtain ⟨v, hv, hv', e3⟩ := hcol _ h1 _ h2 ((Fintype.equivFin C).injective e)
    refine ⟨w + v - w', sub_mem (add_mem hw ⟨inOS_of_mem hv, inOS_of_mem hv'⟩) hw', ?_⟩
    rw [smul_sub, smul_add, ← e1, ← e2, ← e3]; abel

/-- The isomorphism between `Γ` and the norm-one group of `mkOrd`. -/
def gammaEquiv (hA : Aniso a b) (hO : QuaternionKernel.IsOrder O) : gammaW hO W ≃* (mkOrd W hA hO).Γ where
  toFun g := ⟨g.1, g.2⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end

end QuaternionKernel.Lattice
