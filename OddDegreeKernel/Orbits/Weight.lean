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

public import OddDegreeKernel.Orbits.Index

/-! # Weighted counting of orbits of embeddings of a suborder

Right ideals `I(C, λ)` of `O` attached to an ideal class `C` of `L` and a class `λ` of
`(𝓞 L / c)ˣ / (𝓞 L)¹ (R / c)ˣ`, where `c = [𝓞 L : R]`. Away from `c` the ideal is the extension
of an ideal in `C`; at the primes of `c` it is `c ψ(λ) O`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open NumberField
open scoped nonZeroDivisors

noncomputable section

theorem admN_of_mul_left {b c k : ℕ} (h : k ∈ admN (b * c)) : k ∈ admN b :=
  ⟨h.1, (Nat.coprime_mul_iff_right.1 h.2).1⟩

theorem admN_of_mul_right {b c k : ℕ} (h : k ∈ admN (b * c)) : k ∈ admN c :=
  ⟨h.1, (Nat.coprime_mul_iff_right.1 h.2).2⟩

section Loc

variable {D : Type} [Ring D]

theorem nsmul_mem_of {I : AddSubgroup D} (k : ℕ) {x : D} (h : x ∈ I) : (k : D) * x ∈ I := by
  rw [← nsmul_eq_mul]; exact I.nsmul_mem h k

theorem nat_left_comm (k : ℕ) (a z : D) : (k : D) * (a * z) = a * (k * z) :=
  (Nat.cast_commute k a).left_comm z

theorem nat_comm (k : ℕ) (z : D) : (k : D) * z = z * k := (Nat.cast_commute k z).eq

theorem mem_of_coprime {I : AddSubgroup D} {c k : ℕ} (hk : Nat.Coprime k c) {x : D}
    (h1 : (k : D) * x ∈ I) (h2 : (c : D) * x ∈ I) : x ∈ I := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hk
  have : x = a • ((k : D) * x) + b • ((c : D) * x) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, hab, one_smul]
  rw [this]; exact add_mem (zsmul_mem h1 a) (zsmul_mem h2 b)

/-- The elements of `I` up to a denominator prime to `c`. -/
def locI (c : ℕ) (I : AddSubgroup D) : AddSubgroup D where
  carrier := {x | ∃ k ∈ admN c, (k : D) * x ∈ I}
  zero_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk, hx⟩ ⟨l, hl, hy⟩
    refine ⟨k * l, mul_mem hk hl, ?_⟩
    rw [mul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm k, Nat.cast_mul, mul_assoc]; exact nsmul_mem_of l hx
    · rw [Nat.cast_mul, mul_assoc]; exact nsmul_mem_of k hy
  neg_mem' := by
    rintro x ⟨k, hk, hx⟩
    exact ⟨k, hk, by rwa [mul_neg, neg_mem_iff]⟩

variable {c : ℕ} {I J : AddSubgroup D}

theorem le_locI : I ≤ locI c I := fun x hx ↦ ⟨1, one_mem _, by simpa using hx⟩

theorem locI_mono (h : I ≤ J) : locI c I ≤ locI c J := fun _ ⟨k, hk, hx⟩ ↦ ⟨k, hk, h hx⟩

theorem mem_locI_of {k : ℕ} (hk : k ∈ admN c) {x : D} (h : (k : D) * x ∈ locI c I) :
    x ∈ locI c I := by
  obtain ⟨l, hl, hx⟩ := h
  exact ⟨l * k, mul_mem hl hk, by rwa [Nat.cast_mul, mul_assoc]⟩

theorem locI_le {k : ℕ} (hk : k ∈ admN c) (h : ∀ x ∈ I, (k : D) * x ∈ locI c J) :
    locI c I ≤ locI c J := fun _ ⟨_, hl, hx⟩ ↦ mem_locI_of hl (mem_locI_of hk (h _ hx))

theorem locI_locI : locI c (locI c I) = locI c I :=
  le_antisymm (fun _ ⟨_, hk, hx⟩ ↦ mem_locI_of hk hx) le_locI

theorem lmul_locI_le {g : D} (h : ∀ x ∈ I, g * x ∈ locI c J) : lmul g (locI c I) ≤ locI c J :=
  lmul_le.2 fun _ ⟨_, hk, hx⟩ ↦ mem_locI_of hk (by rw [nat_left_comm]; exact h _ hx)

theorem mul_mem_locI {x y : D} (hx : x ∈ locI c I) (h : ∀ x ∈ I, x * y ∈ I) :
    x * y ∈ locI c I := by
  obtain ⟨k, hk, hx⟩ := hx
  exact ⟨k, hk, by rw [← mul_assoc]; exact h _ hx⟩

end Loc

variable {L D : Type} [Field L] [NumberField L] [Ring D]

/-- `ψ` on the integers. -/
abbrev io (ψ : L →+* D) : 𝓞 L →+* D := ψ.comp (algebraMap (𝓞 L) L)

theorem io_apply (ψ : L →+* D) (x : 𝓞 L) : io ψ x = ψ (x : L) := rfl

theorem io_nat_mul (ψ : L →+* D) (k : ℕ) (x : 𝓞 L) (z : D) :
    (k : D) * (io ψ x * z) = io ψ (k * x) * z := by
  rw [map_mul, map_natCast, mul_assoc]

theorem io_io_mul (ψ : L →+* D) (x y : 𝓞 L) (z : D) : io ψ x * (io ψ y * z) = io ψ (x * y) * z := by
  rw [map_mul, mul_assoc]

theorem io_comm (ψ : L →+* D) (x y : L) (z : D) : ψ x * (ψ y * z) = ψ y * (ψ x * z) := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm]

theorem mul_comm' (ψ : L →+* D) (x y : L) : ψ x * ψ y = ψ y * ψ x := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem lmul_inv_cancel (ψ : L →+* D) {l : L} (hl : l ≠ 0) (I : AddSubgroup D) :
    lmul (ψ l⁻¹) (lmul (ψ l) I) = I := by
  rw [lmul_lmul, ← map_mul, inv_mul_cancel₀ hl, map_one, lmul_one]

theorem cancel_left' (ψ : L →+* D) {l : L} (hl : l ≠ 0) {x y : D} (h : ψ l * x = ψ l * y) :
    x = y := by
  have := congrArg (ψ l⁻¹ * ·) h
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul] using this

theorem locI_lmul (ψ : L →+* D) {c : ℕ} {l : L} (hl : l ≠ 0) (I : AddSubgroup D) :
    locI c (lmul (ψ l) I) = lmul (ψ l) (locI c I) := by
  refine le_antisymm ?_ (lmul_locI_le fun x hx ↦ le_locI (mul_mem_lmul hx))
  rintro x ⟨k, hk, hx⟩
  obtain ⟨y, hy, e⟩ := mem_lmul.1 hx
  refine mem_lmul.2 ⟨ψ l⁻¹ * x, ⟨k, hk, ?_⟩, by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hl,
    map_one, one_mul]⟩
  rwa [nat_left_comm, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]

/-- The `𝓞 L`-module generated by `I`. -/
def satI (ψ : L →+* D) (I : AddSubgroup D) : AddSubgroup D := extI ψ I 1 ⊤

theorem mem_satI {ψ : L →+* D} {I : AddSubgroup D} (y : 𝓞 L) {x : D} (hx : x ∈ I) :
    ψ (y : L) * x ∈ satI ψ I := by
  simpa [satI] using mem_extI (ψ := ψ) (r := 1) (a := ⊤) (x := y) trivial hx

theorem le_satI {ψ : L →+* D} {I : AddSubgroup D} : I ≤ satI ψ I := fun x hx ↦ by
  simpa using mem_satI (ψ := ψ) 1 hx

theorem satI_le {ψ : L →+* D} {I J : AddSubgroup D} (h : ∀ y : 𝓞 L, ∀ x ∈ I, ψ (y : L) * x ∈ J) :
    satI ψ I ≤ J := extI_le fun y _ x hx ↦ by rw [one_mul]; exact h y x hx

theorem lmul_satI_le (ψ : L →+* D) (l : L) (I : AddSubgroup D) :
    lmul (ψ l) (satI ψ I) ≤ satI ψ (lmul (ψ l) I) :=
  lmul_extI_le (fun y _ x hx ↦ by
    rw [one_mul, map_mul, mul_assoc, io_comm]; exact mem_satI y (mul_mem_lmul hx)) (by simp)

theorem satI_lmul (ψ : L →+* D) {l : L} (hl : l ≠ 0) (I : AddSubgroup D) :
    satI ψ (lmul (ψ l) I) = lmul (ψ l) (satI ψ I) := by
  refine le_antisymm ?_ (lmul_satI_le ψ l I)
  have := lmul_mono (ψ l) (lmul_satI_le ψ l⁻¹ (lmul (ψ l) I))
  rwa [lmul_inv_cancel ψ hl, lmul_lmul, ← map_mul, mul_inv_cancel₀ hl, map_one, lmul_one] at this

/-- An embedding of `L` that is optimal for `R` at the primes of the index. -/
structure WDat (A : Ord D) (R : Subalgebra ℤ (𝓞 L)) where
  ψ : L →+* D
  r : ℕ
  hr : r ∈ admN (ix R)
  hc : ix R ≠ 0
  hR : ∀ y ∈ R, (r : D) * ψ (y : L) ∈ A.O
  hopt : ∀ y : 𝓞 L, ψ (y : L) ∈ locI (ix R) A.O → y ∈ R

namespace WDat

variable {A : Ord D} {R : Subalgebra ℤ (𝓞 L)} (W : WDat A R)

/-- The scalar `r c`. -/
abbrev rc : ℕ := W.r * ix R

theorem mem_top' (y : 𝓞 L) {o : D} (ho : o ∈ A.O) : (W.rc : D) * (io W.ψ y * o) ∈ A.O := by
  have := A.mul_mem _ (W.hR _ (ix_mul_mem R y)) o ho
  rwa [← io_apply, map_mul, map_natCast, ← mul_assoc, ← Nat.cast_mul, mul_assoc] at this

theorem top_le : extI W.ψ A.O (W.rc : D) ⊤ ≤ A.O := extI_le fun y _ _ ho ↦ W.mem_top' y ho

theorem rc_ne : (W.rc : L) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero W.hr.1 W.hc)

theorem mem_of_locI {k : ℕ} (hk : k ∈ admN (ix R)) {y : 𝓞 L}
    (h : (k : D) * io W.ψ y ∈ locI (ix R) A.O) : y ∈ R := W.hopt y (mem_locI_of hk h)

end WDat

/-- The data of one ideal. -/
structure WId {A : Ord D} {R : Subalgebra ℤ (𝓞 L)} (W : WDat A R) where
  a : (Ideal (𝓞 L))⁰
  t : ℕ
  ht : t ∈ admN (ix R)
  hta : (t : 𝓞 L) ∈ (a : Ideal (𝓞 L))
  lam : 𝓞 L
  mu : 𝓞 L
  s : ℕ
  hs : s ∈ admN (ix R)
  hsm : (s : 𝓞 L) = lam * mu

namespace WId

variable {A : Ord D} {R : Subalgebra ℤ (𝓞 L)} {W : WDat A R} (X : WId W)

/-- The extension of the ideal. -/
def J : AddSubgroup D := extI W.ψ A.O (W.rc : D) X.a

/-- The generator `c λ` at the primes of `c`. -/
def g : L := ((ix R : 𝓞 L) * X.lam : 𝓞 L)

/-- The local part. -/
def K : AddSubgroup D := locI (ix R) (lmul (W.ψ X.g) A.O)

/-- The ideal. -/
def I : AddSubgroup D := X.J ⊓ X.K

theorem J_le : X.J ≤ A.O := (extI_mono le_top).trans W.top_le

theorem mem_J {x : 𝓞 L} (hx : x ∈ (X.a : Ideal (𝓞 L))) {o : D} (ho : o ∈ A.O) :
    (W.rc : D) * (io W.ψ x * o) ∈ X.J := mem_extI hx ho

theorem J_left (y : 𝓞 L) {x : D} (hx : x ∈ X.J) : io W.ψ y * x ∈ X.J :=
  extI_left y (nat_comm _) (mul_mem_lmul hx)

theorem low_J {o : D} (ho : o ∈ A.O) : ((W.rc * X.t : ℕ) : D) * o ∈ X.J := by
  have := X.mem_J X.hta ho
  rwa [map_natCast, ← mul_assoc, ← Nat.cast_mul] at this

theorem g_ne : X.g ≠ 0 := by
  have : X.lam ≠ 0 := Gd.ne_zero ⟨X.s, X.hs, X.mu, X.hsm⟩
  unfold g
  exact_mod_cast mul_ne_zero (Nat.cast_ne_zero.2 W.hc) this

theorem g_mul (z : D) : W.ψ X.g * z = (ix R : D) * (io W.ψ X.lam * z) := by
  rw [g, ← io_apply, map_mul, map_natCast, mul_assoc]

theorem s_mul (z : D) : (X.s : D) * z = io W.ψ X.lam * (io W.ψ X.mu * z) := by
  rw [← mul_assoc, ← map_mul, ← X.hsm, map_natCast]

theorem mem_K {o : D} (ho : o ∈ A.O) : W.ψ X.g * o ∈ X.K := le_locI (mul_mem_lmul ho)

theorem mem_K1 : W.ψ X.g ∈ X.K := by simpa using X.mem_K A.one_mem

theorem c_mem_K {x : D} (hx : x ∈ X.J) : (ix R : D) * x ∈ X.K :=
  mem_locI_of X.hs (by
    rw [nat_left_comm, X.s_mul, ← g_mul]; exact X.mem_K (X.J_le (X.J_left _ hx)))

theorem low_K {o : D} (ho : o ∈ A.O) : ((W.r * X.t : ℕ) : D) * (W.ψ X.g * o) ∈ X.I := by
  refine ⟨show _ ∈ X.J from ?_, nsmul_mem_of _ (X.mem_K ho)⟩
  have := X.mem_J ((X.a : Ideal (𝓞 L)).mul_mem_right X.lam X.hta) ho
  rw [io_nat_mul] at this
  rw [g, ← io_apply, io_nat_mul]
  convert this using 3
  push_cast; ring

theorem rt_mem : W.r * X.t ∈ admN (ix R) := mul_mem W.hr X.ht

theorem low_I {o : D} (ho : o ∈ A.O) : ((ix R * (W.rc * X.t) : ℕ) : D) * o ∈ X.I := by
  rw [Nat.cast_mul, mul_assoc]
  have := X.low_J ho
  exact ⟨nsmul_mem_of _ this, X.c_mem_K this⟩

theorem low_ne : ix R * (W.rc * X.t) ≠ 0 :=
  mul_ne_zero W.hc (mul_ne_zero (mul_ne_zero W.hr.1 W.hc) X.ht.1)

theorem rIdeal : RIdeal A.O X.I where
  le := inf_le_left.trans X.J_le
  mul_mem x hx y hy := ⟨extI_right A hx.1 hy, mul_mem_locI hx.2 (by
    rintro _ ⟨o, ho, rfl⟩
    exact ⟨o * y, A.mul_mem _ ho _ hy, (mul_assoc _ _ _).symm⟩)⟩
  fin h0 := A.fin_nsmul X.low_ne (AddSubgroup.relIndex_eq_zero_of_le_left
    (lmul_le.2 fun _ ho ↦ X.low_I ho) h0)

theorem K_left {y : 𝓞 L} (hy : y ∈ R) {x : D} (hx : x ∈ X.K) : io W.ψ y * x ∈ X.K := by
  refine lmul_locI_le (g := io W.ψ y) (J := lmul (W.ψ X.g) A.O) ?_ (mul_mem_lmul hx)
  intro x hx
  obtain ⟨o, ho, rfl⟩ := mem_lmul.1 hx
  refine ⟨W.r, W.hr, mem_lmul.2 ⟨_, A.mul_mem _ (W.hR y hy) o ho, ?_⟩⟩
  simp only [io_apply, mul_assoc]
  rw [← nat_left_comm, io_comm]

theorem I_left {y : 𝓞 L} (hy : y ∈ R) : lmul (W.ψ y) X.I ≤ X.I :=
  lmul_le.2 fun _ hx ↦ ⟨X.J_left y hx.1, X.K_left hy hx.2⟩

theorem sat_I : satI W.ψ X.I = X.J := by
  refine le_antisymm (satI_le fun y x hx ↦ X.J_left y hx.1) fun x hx ↦ ?_
  refine mem_of_coprime (k := X.s * (W.r * X.t)) (mul_mem X.hs X.rt_mem).2 ?_
    (le_satI ⟨nsmul_mem_of _ hx, X.c_mem_K hx⟩)
  refine (extI_le (J := (satI W.ψ X.I).comap (AddMonoidHom.mulLeft
    ((X.s * (W.r * X.t) : ℕ) : D))) fun y hy o ho ↦ ?_) hx
  change ((X.s * (W.r * X.t) : ℕ) : D) * ((W.rc : D) * (io W.ψ y * o)) ∈ satI W.ψ X.I
  have := mem_satI (ψ := W.ψ) (W.r * (y * X.mu)) (X.low_K ho)
  rw [g, ← io_apply, ← io_apply, io_nat_mul, io_io_mul] at this
  rw [io_nat_mul, io_nat_mul]
  convert this using 3
  push_cast; rw [X.hsm]; ring

theorem loc_I : locI (ix R) X.I = X.K := by
  refine le_antisymm ((locI_mono inf_le_right).trans locI_locI.le) ?_
  refine locI_le X.rt_mem ?_
  intro x hx
  obtain ⟨o, ho, rfl⟩ := mem_lmul.1 hx
  exact le_locI (X.low_K ho)

theorem mem_loc_of {z : 𝓞 L} (h : io W.ψ z * W.ψ X.g ∈ X.K) : z ∈ R := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨o, ho, e⟩ := mem_lmul.1 h
  rw [io_apply, mul_comm' W.ψ (z : L) X.g, nat_left_comm] at e
  rw [cancel_left' W.ψ X.g_ne e] at ho
  exact W.mem_of_locI hk (le_locI ho)

theorem mem_of_stab {k : ℕ} (hk : k ∈ admN (ix R)) {z : 𝓞 L}
    (h : lmul ((k : D) * io W.ψ z) X.I ≤ X.I) : z ∈ R := by
  refine X.mem_loc_of (mem_locI_of hk ?_)
  change _ ∈ X.K
  rw [← X.loc_I, ← mul_assoc]
  exact lmul_locI_le (fun x hx ↦ le_locI (h (mul_mem_lmul hx)))
    (mul_mem_lmul (X.loc_I ▸ X.mem_K1))

theorem isIntegral_of_J {l : L} (h : lmul (W.ψ l) X.J ≤ X.J) : IsIntegral ℤ l := by
  refine isIntegral_of_stab A X.J_le (z := ((W.rc * X.t : ℕ) : L))
    (Nat.cast_ne_zero.2 (mul_ne_zero (mul_ne_zero W.hr.1 W.hc) X.ht.1)) ?_ h
  simpa using X.low_J A.one_mem

theorem exists_unit {l : L} (hl : l ≠ 0) (h : X.J = lmul (W.ψ l) X.J) :
    ∃ u : (𝓞 L)ˣ, ((u : 𝓞 L) : L) = l := by
  have h1 := X.isIntegral_of_J h.ge
  have h2 : IsIntegral ℤ l⁻¹ := X.isIntegral_of_J (by
    conv_lhs => rw [h, lmul_inv_cancel W.ψ hl])
  exact ⟨⟨⟨l, h1⟩, ⟨l⁻¹, h2⟩, RingOfIntegers.ext (mul_inv_cancel₀ hl),
    RingOfIntegers.ext (inv_mul_cancel₀ hl)⟩, rfl⟩

theorem eq_of_I (Y : WId W) {l : L} (h : X.I = lmul (W.ψ l) Y.I) :
    ClassGroup.mk0 X.a = ClassGroup.mk0 Y.a ∧
      (X.a = Y.a → ∃ u : (𝓞 L)ˣ, Rel R ((u : 𝓞 L) * Y.lam) X.lam) := by
  have hl : l ≠ 0 := by
    rintro rfl
    have h0 : ((ix R * (W.rc * X.t) : ℕ) : D) * 1 ∈ lmul (W.ψ 0) Y.I := h ▸ X.low_I A.one_mem
    obtain ⟨_, -, e⟩ := mem_lmul.1 h0
    rw [map_zero, zero_mul, mul_one, ← map_natCast W.ψ, eq_comm, map_eq_zero_iff W.ψ
      (by have := A.nontrivial; exact W.ψ.injective)] at e
    exact Nat.cast_ne_zero.2 X.low_ne e
  have hJ : X.J = lmul (W.ψ l) Y.J := by rw [← sat_I, ← sat_I, h, satI_lmul _ hl]
  refine ⟨mk0_eq_of_extI A W.top_le (nat_comm _) W.rc_ne (map_natCast _ _) hJ, fun ha ↦ ?_⟩
  rw [show Y.J = X.J by rw [J, J, ha]] at hJ
  obtain ⟨u, rfl⟩ := X.exists_unit hl hJ
  refine ⟨u, X.s, X.hs, X.mu * (u * Y.lam), X.mem_loc_of ?_, by rw [X.hsm]; ring⟩
  have hK : io W.ψ u * W.ψ Y.g ∈ X.K := by
    rw [← loc_I, h, locI_lmul _ hl, loc_I]; exact mul_mem_lmul Y.mem_K1
  have hK' := nsmul_mem_of X.s hK
  rw [g, ← io_apply, ← map_natCast (io W.ψ), ← map_mul, ← map_mul] at hK'
  rw [g, ← io_apply, ← map_mul]
  convert hK' using 2
  rw [X.hsm]; ring

end WId

/-! ### Cosets of units -/

/-- The coset of `s` for the units with property `P`. -/
def cosetU (P : 𝓞 L → Prop) (s : (𝓞 L)ˣ) : Set (𝓞 L)ˣ :=
  {s' | Algebra.norm ℚ ((s' : 𝓞 L) : L) = 1 ∧ P ((s⁻¹ * s' : (𝓞 L)ˣ) : 𝓞 L)}

/-- The cosets of the norm-one units. -/
abbrev CosU (P : 𝓞 L → Prop) : Type :=
  {c : Set (𝓞 L)ˣ // ∃ s : (𝓞 L)ˣ, Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 ∧ c = cosetU P s}

theorem le_nCos {P : 𝓞 L → Prop} (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (hinv : ∀ s ∈ N1 L, P s → P ((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L))
    {N : ℕ} (hN : N ≠ 0) (hcong : ∀ y : 𝓞 L, P (1 + N * y))
    {K : Type} [Finite K] (σ : K → (𝓞 L)ˣ) (hσ : ∀ k, Algebra.norm ℚ ((σ k : 𝓞 L) : L) = 1)
    (hsep : ∀ k k', P (((σ k)⁻¹ * σ k' : (𝓞 L)ˣ) : 𝓞 L) → k = k') :
    Nat.card K ≤ Nat.card (CosU P) := by
  classical
  have hsub : ∀ s t : (𝓞 L)ˣ, P ((s⁻¹ * t : (𝓞 L)ˣ) : 𝓞 L) → cosetU P t ⊆ cosetU P s :=
    fun s t h u hu ↦ ⟨hu.1, by
      have := hmul _ _ h hu.2
      rwa [← Units.val_mul, mul_assoc, mul_inv_cancel_left] at this⟩
  have := finite_qc (L := L) hN
  let mk : N1 L → CosU P := fun s ↦ ⟨cosetU P s, s, mem_N1.1 s.2, rfl⟩
  have hmk : ∀ s t : N1 L, qc N ((s : (𝓞 L)ˣ) : 𝓞 L) = qc N ((t : (𝓞 L)ˣ) : 𝓞 L) → mk s = mk t := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ e
    have hP : P ((s⁻¹ * t : (𝓞 L)ˣ) : 𝓞 L) := by
      obtain ⟨z, hz⟩ := qc_eq.1 e.symm
      convert hcong (((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L) * z) using 1
      have e1 : ((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L) * s = 1 := s.inv_mul
      rw [Units.val_mul]
      linear_combination ((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L) * hz + e1
    have hP' := hinv _ (mul_mem (inv_mem hs) ht) hP
    rw [_root_.mul_inv_rev, inv_inv] at hP'
    exact Subtype.ext (Set.Subset.antisymm (hsub t s hP') (hsub s t hP))
  have : Nonempty (CosU P) := ⟨mk 1⟩
  have : Finite (CosU P) := by
    refine Finite.of_surjective (fun q : Qc L N ↦
      mk (Function.invFun (fun s : N1 L ↦ qc N ((s : (𝓞 L)ˣ) : 𝓞 L)) q)) ?_
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨qc N (s : 𝓞 L), hmk _ ⟨s, mem_N1.2 hs⟩ (Function.invFun_eq
      (f := fun s : N1 L ↦ qc N ((s : (𝓞 L)ˣ) : 𝓞 L)) ⟨⟨s, mem_N1.2 hs⟩, rfl⟩)⟩
  refine Nat.card_le_card_of_injective (fun k ↦ mk ⟨σ k, mem_N1.2 (hσ k)⟩) fun k k' e ↦ ?_
  have e : cosetU P (σ k) = cosetU P (σ k') := congrArg Subtype.val e
  have : σ k' ∈ cosetU P (σ k') := ⟨hσ k', by simpa using h1⟩
  rw [← e] at this
  exact hsep k k' this.2

/-! ### The count -/

/-- **Weighted orbit count.** -/
theorem exists_weighted [Algebra ℚ D] (A : Ord D) {b : ℕ} (hb : b ≠ 0) :
    ∃ m ∈ admN b, ∃ M : ℕ, 0 < M ∧
      ∀ {L : Type} [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L)) (W : WDat A R) (ω : L),
        Odd (Module.finrank ℚ L) → Nat.Coprime (ix R) b → (m : ℕ) ∈ admN (ix R) → W.r ∈ admN b →
        (∀ p ∈ (ix R).primeFactors,
          2 * (Module.finrank ℚ L * ArithmeticFunction.cardFactors (ix R)) ≤ p) →
        (∀ c : D, c * W.ψ ω = W.ψ ω * c → ∃ l, W.ψ l = c) →
        (∀ s : (𝓞 L)ˣ, Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 → ∀ g : Dˣ,
          cj g (W.ψ ((s : 𝓞 L) : L)) ∈ A.O → cj g (W.ψ (((s⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L)) ∈ A.O) →
        ∃ P : Finset Dˣ,
          (∀ g ∈ P, ∀ y ∈ R, (m : D) * cj g (W.ψ (y : L)) ∈ A.O) ∧
          (∀ g ∈ P, ∀ h ∈ P, Conj A.O (W.ψ ω) g h → g = h) ∧
          classNumber L * ix R ≤
            2 * M * ∑ g ∈ P, Nat.card (CosU fun y : 𝓞 L ↦ cj g (W.ψ (y : L)) ∈ A.O) := by
  have hnO : ∀ r : ℕ, (r : D) ∈ A.O := fun r ↦ by simpa using A.O.nsmul_mem A.one_mem r
  obtain ⟨m, M, hM, H⟩ := exists_repsO A (fun r : admN b => ((r : ℕ) : D))
    (fun r t => by simp) (fun r => hnO _) (fun r z => nat_comm _ z)
    (fun r => A.fin_nsmul r.2.1)
  refine ⟨m, m.2, M, hM, ?_⟩
  intro L _ _ R W ω hodd hcb hmc hrb hbig hcen hinv
  obtain ⟨Λ, K, _, _, lam, σ, hcard, hlam, hdist, hσ, hσsep⟩ := exists_classes R W.hc hodd hbig
  have := Fintype.ofFinite Λ
  choose a ha t ht hta using exists_ideal_adm (L := L) (mul_ne_zero hb W.hc)
  choose s hs mu hsm using hlam
  let X : ClassGroup (𝓞 L) × Λ → WId W := fun p ↦
    ⟨a p.1, t p.1, admN_of_mul_right (ht p.1), hta p.1, lam p.2, mu p.2, s p.2, hs p.2, hsm p.2⟩
  have hadm : ∀ p, ix R * (W.rc * (X p).t) ∈ admN b := fun p ↦
    mul_mem ⟨W.hc, hcb⟩ (mul_mem (mul_mem hrb ⟨W.hc, hcb⟩) (admN_of_mul_left (ht p.1)))
  obtain ⟨P, hP, hin, hsep, hst⟩ := H (fun p ↦ (X p).I) (W.ψ ω)
    ((fun y : 𝓞 L ↦ W.ψ (y : L)) '' R) (fun c ↦ ∃ l, W.ψ l = c) (fun p ↦ (X p).rIdeal)
    (fun p ↦ ⟨⟨_, hadm p⟩, lmul_le.2 fun _ ho ↦ (X p).low_I ho⟩)
    (by rintro p _ ⟨y, hy, rfl⟩; exact (X p).I_left hy) hcen (by
      rintro ⟨C, i⟩ ⟨C', j⟩ _ ⟨l, rfl⟩ h
      obtain ⟨h1, h2⟩ := (X (C, i)).eq_of_I (X (C', j)) h
      obtain rfl : C = C' := (ha C).symm.trans (h1.trans (ha C'))
      obtain ⟨u, hu⟩ := h2 rfl
      rw [hdist i j u hu])
  refine ⟨P, fun g hg y hy ↦ hin g hg _ ⟨y, hy, rfl⟩, hsep, ?_⟩
  have hK : ∀ g ∈ P, Nat.card K ≤ Nat.card (CosU fun y : 𝓞 L ↦ cj g (W.ψ (y : L)) ∈ A.O) := by
    intro g hg
    obtain ⟨p, hp⟩ := hst g hg
    have hcj : ∀ x y : D, cj g (x * y) = cj g x * cj g y := fun x y ↦ by simp [cj, mul_assoc]
    have hcj1 : cj g 1 = 1 := by simp [cj]
    refine le_nCos (by simpa [hcj1] using A.one_mem) (fun x y hx hy ↦ ?_)
      (fun s hs ↦ hinv s (mem_N1.1 hs) g) (N := m * ix R) (mul_ne_zero m.2.1 W.hc)
      (fun y ↦ ?_) σ hσ fun k k' h ↦ hσsep k k' ((X p).mem_of_stab hmc (hp _ h))
    · rw [← io_apply, map_mul, hcj]; exact A.mul_mem _ hx _ hy
    · rw [← io_apply, map_add, map_one, Nat.cast_mul (α := 𝓞 L), mul_assoc, map_mul,
        map_natCast, show ∀ x y, cj g (x + y) = cj g x + cj g y from
          fun x y ↦ by simp [cj, mul_add, add_mul], hcj1, hcj,
        show cj g (m : ℕ) = (m : ℕ) by rw [cj, ← nat_comm, mul_assoc, Units.inv_mul, mul_one]]
      exact add_mem A.one_mem (hin g hg _ ⟨_, ix_mul_mem R y, rfl⟩)
  have hsum := Finset.card_nsmul_le_sum P _ _ hK
  rw [smul_eq_mul] at hsum
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := Λ)] at hP
  calc classNumber L * ix R ≤ classNumber L * (2 * (Nat.card K * Nat.card Λ)) :=
        Nat.mul_le_mul_left _ hcard
    _ = 2 * ((Fintype.card (ClassGroup (𝓞 L)) * Nat.card Λ) * Nat.card K) := by
        unfold classNumber; ring
    _ ≤ 2 * ((M * P.card) * Nat.card K) := by gcongr
    _ = 2 * M * (P.card * Nat.card K) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

end

end CountPart.OR
