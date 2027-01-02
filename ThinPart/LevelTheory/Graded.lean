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

public import ThinPart.LevelTheory.FixCoset

@[expose] public section

set_option linter.all false

/-!
# The graded bound for fixed cosets in a congruence filtration

`W j` is a filtration of a group by subgroups, with a map `ℓ` to a filtered additive group
`L j` that is additive on `W j` modulo `L (2 j)`. An automorphism group `S` acts, and `Φ x`
is a word in the commutators `x⁻¹ s x s⁻¹` with `ℓ (Φ x) ≡ θ (ℓ x)`, where `θ` is an injective
endomorphism with `L (j + c) ≤ θ (L j)`.

For an arbitrary `S`-stable subgroup `H` containing some `W N`, the number of fixed cosets of
`H` in `W 1` is at most `r ^ (2 c)`, where `r` bounds `[W j : W (j + 1)]`. In particular it is
`1` when `c = 0`.
-/

set_option autoImplicit false

namespace LevelTheory

noncomputable section

variable {G : Type*} [Group G]

theorem relIndex_ne_zero_of_le {A B C : Subgroup G} (h : A.relIndex C ≠ 0) (hB : B ≤ C) :
    A.relIndex B ≠ 0 := fun h0 => h (Subgroup.relIndex_eq_zero_of_le_right hB h0)

theorem relIndex_conjS (x : G) (A B : Subgroup G) :
    (conjS x A).relIndex (conjS x B) = A.relIndex B := by
  have e : ∀ C : Subgroup G, conjS x C = C.map (MulAut.conj x).toMonoidHom := fun C => by
    ext y; rw [mem_conjS, Subgroup.mem_map_equiv]; simp
  rw [e, e]; exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj x).injective

theorem conjS_inf (x : G) (A B : Subgroup G) : conjS x (A ⊓ B) = conjS x A ⊓ conjS x B := rfl

theorem conjS_eq {W N : Subgroup G} (h : Stable W N) {x : G} (hx : x ∈ W) : conjS x N = N := by
  ext y
  rw [mem_conjS]
  refine ⟨fun hy => by simpa [mul_assoc] using h x hx _ hy, fun hy => ?_⟩
  simpa using h _ (inv_mem hx) y hy

/-- A filtered group with an additive model and a witness map. -/
structure Graded (G M : Type*) [Group G] [AddCommGroup M] where
  W : ℕ → Subgroup G
  L : ℕ → AddSubgroup M
  ℓ : G → M
  θ : M →+ M
  Φ : G → G
  S : Subgroup G
  c : ℕ
  anti : Antitone W
  antiL : Antitone L
  norm : ∀ j, Stable (W 0) (W j)
  fin : ∀ j, (W (j + 1)).relIndex (W j) ≠ 0
  mem : ∀ j x, 1 ≤ j → x ∈ W j → ℓ x ∈ L j
  mul : ∀ j x y, 1 ≤ j → x ∈ W j → y ∈ W j → ℓ (x * y) - (ℓ x + ℓ y) ∈ L (2 * j)
  of_mem : ∀ j i x, 1 ≤ j → x ∈ W j → ℓ x ∈ L i → x ∈ W i
  conj : ∀ j i x y, 1 ≤ j → 1 ≤ i → x ∈ W j → y ∈ W i → ℓ (x * y * x⁻¹) - ℓ y ∈ L (i + j)
  θ_inj : Function.Injective θ
  surj : ∀ j a, a ∈ L (j + c) → ∃ b ∈ L j, θ b = a
  Φ_mem : ∀ j x, 1 ≤ j → x ∈ W j → Φ x ∈ W j ∧ ℓ (Φ x) - θ (ℓ x) ∈ L (2 * j)
  Φ_sub : ∀ (H : Subgroup G) x, (∀ s ∈ S, dsp x s ∈ H) → Φ x ∈ H

namespace Graded

variable {M : Type*} [AddCommGroup M] (D : Graded G M) {j i : ℕ} {x y : G} {H : Subgroup G}

theorem relIndex_add_ne_zero (j m : ℕ) : (D.W (j + m)).relIndex (D.W j) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ← Subgroup.relIndex_mul_relIndex (D.W (j + m + 1)) (D.W (j + m)) (D.W j)
      (D.anti (by omega)) (D.anti (by omega))]
    exact mul_ne_zero (D.fin _) ih

theorem relIndex_ne_zero' (h : j ≤ i) : (D.W i).relIndex (D.W j) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h; exact D.relIndex_add_ne_zero j m

theorem relIndex_add_le {r : ℕ} (hr : ∀ j, (D.W (j + 1)).relIndex (D.W j) ≤ r) (j m : ℕ) :
    (D.W (j + m)).relIndex (D.W j) ≤ r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ← Subgroup.relIndex_mul_relIndex (D.W (j + m + 1)) (D.W (j + m)) (D.W j)
      (D.anti (by omega)) (D.anti (by omega)), pow_succ']
    exact Nat.mul_le_mul (hr _) ih

theorem ℓ_one (hj : 1 ≤ j) : D.ℓ 1 ∈ D.L (2 * j) := by
  simpa using neg_mem (D.mul j 1 1 hj (one_mem _) (one_mem _))

theorem ℓ_inv (hj : 1 ≤ j) (hx : x ∈ D.W j) : D.ℓ x⁻¹ + D.ℓ x ∈ D.L (2 * j) := by
  have h := D.mul j x⁻¹ x hj (inv_mem hx) hx
  rw [inv_mul_cancel] at h
  simpa using sub_mem (D.ℓ_one hj) h

theorem ℓ_inv_mul (hj : 1 ≤ j) (hx : x ∈ D.W j) (hy : y ∈ D.W j) :
    D.ℓ (x⁻¹ * y) - (D.ℓ y - D.ℓ x) ∈ D.L (2 * j) := by
  convert add_mem (D.mul j x⁻¹ y hj (inv_mem hx) hy) (D.ℓ_inv hj hx) using 1; abel

/-- The image of `L j` under `θ`. -/
def I (j : ℕ) : AddSubgroup M := (D.L j).map D.θ

theorem le_I (j : ℕ) : D.L (j + D.c) ≤ D.I j := fun a ha => D.surj j a ha

theorem I_anti : Antitone D.I := fun _ _ h => AddSubgroup.map_mono (D.antiL h)

theorem θ_mem_I {a : M} : D.θ a ∈ D.I j ↔ a ∈ D.L j :=
  ⟨fun ⟨_, hb, e⟩ => D.θ_inj e ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

theorem deep (hj : D.c < j) {a : M} (ha : a ∈ D.L (2 * j)) : a ∈ D.I (j + 1) :=
  D.le_I _ (D.antiL (by omega) ha)

/-- Elements of `H ⊓ W j` whose model lies in `θ (L j)`. -/
def K (H : Subgroup G) (j : ℕ) (hj : D.c < j) : Subgroup G where
  carrier := {x | x ∈ H ∧ x ∈ D.W j ∧ D.ℓ x ∈ D.I j}
  one_mem' := ⟨one_mem _, one_mem _, D.I_anti (Nat.le_succ j) (D.deep hj (D.ℓ_one (by omega)))⟩
  mul_mem' := by
    rintro x y ⟨hx, hx', hx''⟩ ⟨hy, hy', hy''⟩
    refine ⟨mul_mem hx hy, mul_mem hx' hy', ?_⟩
    simpa using add_mem (D.I_anti (Nat.le_succ j) (D.deep hj (D.mul j x y (by omega) hx' hy')))
      (add_mem hx'' hy'')
  inv_mem' := by
    rintro x ⟨hx, hx', hx''⟩
    refine ⟨inv_mem hx, inv_mem hx', ?_⟩
    simpa using sub_mem (D.I_anti (Nat.le_succ j) (D.deep hj (D.ℓ_inv (by omega) hx'))) hx''

theorem mem_K {hj : D.c < j} : x ∈ D.K H j hj ↔ x ∈ H ∧ x ∈ D.W j ∧ D.ℓ x ∈ D.I j := Iff.rfl

theorem K_le (hj : D.c < j) : D.K H j hj ≤ H ⊓ D.W j := fun _ hx => ⟨hx.1, hx.2.1⟩

theorem le_K (hj : D.c < j) : H ⊓ D.W (j + D.c) ≤ D.K H j hj := fun x hx =>
  ⟨hx.1, D.anti (Nat.le_add_right _ _) hx.2, D.le_I j (D.mem _ x (by omega) hx.2)⟩

theorem K_succ_le (hj : D.c < j) : D.K H (j + 1) (by omega) ≤ D.K H j hj := fun _ hx =>
  ⟨hx.1, D.anti (Nat.le_succ j) hx.2.1, D.I_anti (Nat.le_succ j) hx.2.2⟩

theorem conjS_W {z : G} (hz : z ∈ D.W 0) (i : ℕ) : conjS z (D.W i) = D.W i := conjS_eq (D.norm i) hz

theorem K_conjS {z : G} (hj : D.c < j) (hz : z ∈ D.W j) (hi : D.c < i) :
    D.K (conjS z H) i hi = conjS z (D.K H i hi) := by
  ext y
  have hz0 : z ∈ D.W 0 := D.anti (Nat.zero_le _) hz
  have hW : z⁻¹ * y * z ∈ D.W i ↔ y ∈ D.W i := by rw [← mem_conjS, D.conjS_W hz0]
  rw [mem_conjS, mem_K, mem_K, mem_conjS, hW]
  refine and_congr_right fun _ => and_congr_right fun hy => ?_
  have h := D.conj j i z⁻¹ y (by omega) (by omega) (inv_mem hz) hy
  rw [inv_inv] at h
  have h' : D.ℓ (z⁻¹ * y * z) - D.ℓ y ∈ D.I i := D.le_I i (D.antiL (by omega) h)
  exact ⟨fun h1 => by simpa using add_mem h' h1, fun h1 => by simpa using sub_mem h1 h'⟩

/-- Passing from `W j` to `W i`, `j ≤ i`. -/
theorem step {b f : ℕ} (hji : j ≤ i) (hS : Stable D.S H)
    (h1 : CntLe (fixSet (D.W j) H D.S) (D.W i ⊔ H ⊓ D.W j : Subgroup G) b)
    (h2 : ∀ z ∈ fixSet (D.W j) H D.S,
      CntLe (fixSet (D.W i) (conjS z H) D.S) (conjS z H) f) :
    CntLe (fixSet (D.W j) H D.S) H (b * f) := by
  refine cntLe_mul h1 fun z hz => (cntLe_fiber hS (D.anti hji) hz (h2 z hz)).of_subset
    (fun y hy => ⟨hy.1, ?_⟩) le_rfl
  obtain ⟨w, hw, k, hk, e⟩ := mem_sup_of_stable
    (K := H ⊓ D.W j) (fun s hs => D.norm i s (D.anti (Nat.zero_le _) hs.2)) hy.2
  refine ⟨z * w * z⁻¹, D.norm i z (D.anti (Nat.zero_le _) hz.1) w hw, k, hk.1, ?_⟩
  rw [← mul_inv_cancel_left z y, e]; group

/-! ### One layer -/

theorem Φ_K (hj : D.c < j) (hx : x ∈ fixSet (D.W j) H D.S) : D.Φ x ∈ D.K H j hj := by
  obtain ⟨h1, h2⟩ := D.Φ_mem j x (by omega) hx.1
  refine ⟨D.Φ_sub H x hx.2, h1, ?_⟩
  simpa using add_mem (D.I_anti (Nat.le_succ j) (D.deep hj h2))
    (D.θ_mem_I.2 (D.mem j x (by omega) hx.1))

/-- The number of fixed cosets in one layer. -/
theorem layer (hj : D.c < j) (hS : Stable D.S H) {B : ℕ}
    (hB : j + 1 + D.c ≤ B) (hH : D.W B ≤ H) :
    CntLe (fixSet (D.W j) H D.S) (D.W (j + 1) ⊔ H ⊓ D.W j : Subgroup G)
      ((D.K H (j + 1) (by omega)).relIndex (D.K H j hj) /
        (D.W (j + 1)).relIndex (H ⊓ D.W j)) := by
  have j1 : 1 ≤ j := by omega
  have hfin : (D.K H (j + 1) (by omega)).relIndex (D.K H j hj) ≠ 0 := fun h0 =>
    relIndex_ne_zero_of_le (D.relIndex_ne_zero' (show j ≤ B by omega))
      ((D.K_le hj).trans inf_le_right) (Subgroup.relIndex_eq_zero_of_le_left
        ((le_inf hH (D.anti hB)).trans (D.le_K _)) h0)
  have hmem : ∀ x ∈ fixSet (D.W j) H D.S, ∀ h ∈ H ⊓ D.W j, x * h ∈ fixSet (D.W j) H D.S :=
    fun x hx h hh => ⟨mul_mem hx.1 hh.2, fun s hs => by
      rw [dsp_mul]
      exact mul_mem (mul_mem (mul_mem (inv_mem hh.1) (hx.2 s hs)) hh.1) (dsp_mem hS hh.1 hs)⟩
  refine cntLe_of_prod hfin (relIndex_ne_zero_of_le (D.fin j) inf_le_right)
    (fun x h => D.Φ (x * h)) (fun x hx h hh => D.Φ_K hj (hmem x hx h hh)) ?_
  intro x hx y hy h hh h' hh' e
  have hx' := (hmem x hx h hh).1
  have hy' := (hmem y hy h' hh').1
  obtain ⟨f1, f2⟩ := D.Φ_mem j _ j1 hx'
  obtain ⟨g1, g2⟩ := D.Φ_mem j _ j1 hy'
  have hI : D.θ (D.ℓ (y * h') - D.ℓ (x * h)) ∈ D.I (j + 1) := by
    have := sub_mem (sub_mem (add_mem e.2.2 (D.deep hj f2)) (D.deep hj g2))
      (D.deep hj (D.ℓ_inv_mul j1 f1 g1))
    rw [map_sub]; convert this using 1; abel
  have hL : D.ℓ ((x * h)⁻¹ * (y * h')) ∈ D.L (j + 1) := by
    simpa using add_mem (D.antiL (show j + 1 ≤ 2 * j by omega) (D.ℓ_inv_mul j1 hx' hy'))
      (D.θ_mem_I.1 hI)
  have hw := D.of_mem j (j + 1) _ j1 (mul_mem (inv_mem hx') hy') hL
  refine ⟨?_, fun hxy => ?_⟩
  · have : x⁻¹ * y = h * ((x * h)⁻¹ * (y * h')) * h'⁻¹ := by group
    rw [SetLike.mem_coe, this]
    exact mul_mem (mul_mem (Subgroup.mem_sup_right hh) (Subgroup.mem_sup_left hw))
      (inv_mem (Subgroup.mem_sup_right hh'))
  · subst hxy; simpa [mul_assoc] using hw

/-! ### Induction over the layers -/

theorem le_conjS {B : ℕ} {z : G} (hz : z ∈ D.W 0) (hH : D.W B ≤ H) : D.W B ≤ conjS z H := by
  rw [← D.conjS_W hz B]; exact Subgroup.comap_mono hH

/-- Below depth `c`, the count is controlled by the index of `W (N + c)` in `K j` against
its index in `H ⊓ W j`. -/
theorem deep_bound {N : ℕ} (t : ℕ) :
    ∀ (j : ℕ) (hj : D.c < j) (H : Subgroup G), j + t = N → Stable D.S H → D.W N ≤ H →
      ∃ f : ℕ, CntLe (fixSet (D.W j) H D.S) H f ∧
        f * (D.W (N + D.c)).relIndex (H ⊓ D.W j) ≤
          (D.W (N + D.c)).relIndex (D.K H j hj) * (D.W (N + D.c)).relIndex (D.W N) := by
  induction t with
  | zero =>
    rintro j hj H rfl - hH
    rw [Nat.add_zero] at hH ⊢
    refine ⟨1, cntLe_one fun x hx y hy => hH (mul_mem (inv_mem hx.1) hy.1), ?_⟩
    rw [one_mul, inf_eq_right.2 hH]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (relIndex_ne_zero_of_le
      (D.relIndex_add_ne_zero _ _) ((D.K_le hj).trans inf_le_right)))
  | succ t ih =>
    intro j hj H hjN hS hH
    have hjN' : j + 1 + t = N := by rw [← hjN]; ring
    clear hjN
    have hjN := hjN'
    have hB' : D.W (N + D.c) ≤ H := (D.anti (by omega)).trans hH
    set A := (D.W (N + D.c)).relIndex (H ⊓ D.W (j + 1))
    set A' := (D.W (N + D.c)).relIndex (D.K H (j + 1) (by omega))
    set Q := (D.W (N + D.c)).relIndex (D.W N)
    have hA0 : A ≠ 0 := relIndex_ne_zero_of_le (D.relIndex_ne_zero' (by omega)) inf_le_right
    -- use the largest admissible bound
    refine ⟨_, D.step (f := A' * Q / A) (Nat.le_succ j) hS (D.layer hj hS (B := N + D.c) (by omega) hB') fun z hz => ?_, ?_⟩
    · have hz0 : z ∈ D.W 0 := D.anti (Nat.zero_le _) hz.1
      obtain ⟨g, hg, hg'⟩ := ih (j + 1) (by omega) (conjS z H) (by omega) (stable_conjS hS hz)
        (D.le_conjS hz0 hH)
      rw [D.K_conjS hj hz.1, ← D.conjS_W hz0 (j + 1), ← conjS_inf, ← D.conjS_W hz0 (N + D.c),
        relIndex_conjS, relIndex_conjS] at hg'
      exact hg.mono ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hA0)).2 hg')
    · have e1 : (D.W (N + D.c)).relIndex (H ⊓ D.W j) =
          A * (D.W (j + 1)).relIndex (H ⊓ D.W j) := by
        rw [← Subgroup.relIndex_mul_relIndex _ (H ⊓ D.W (j + 1)) _
          (le_inf hB' (D.anti (by omega))) (inf_le_inf_left _ (D.anti (Nat.le_succ j))),
          ← Subgroup.inf_relIndex_right (D.W (j + 1)) (H ⊓ D.W j), inf_left_comm,
          inf_eq_left.2 (D.anti (Nat.le_succ j))]
      have e2 : (D.W (N + D.c)).relIndex (D.K H j hj) =
          A' * (D.K H (j + 1) (by omega)).relIndex (D.K H j hj) :=
        (Subgroup.relIndex_mul_relIndex _ _ _
          ((le_inf hB' (D.anti (by omega))).trans (D.le_K _)) (D.K_succ_le hj)).symm
      rw [e1, e2]
      calc _ = (_ * (D.W (j + 1)).relIndex (H ⊓ D.W j)) * (A' * Q / A * A) := by ring
        _ ≤ (D.K H (j + 1) (by omega)).relIndex (D.K H j hj) * (A' * Q) :=
          Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = _ := by ring

/-- **The graded bound.** -/
theorem bound {N r : ℕ} (hr : ∀ j, (D.W (j + 1)).relIndex (D.W j) ≤ r) (hS : Stable D.S H)
    (hH : D.W N ≤ H) : CntLe (fixSet (D.W 1) H D.S) H (r ^ (2 * D.c)) := by
  set N' := N + D.c + 1
  have hN' : D.W N' ≤ H := (D.anti (by omega)).trans hH
  have hj : D.c < 1 + D.c := by omega
  have hdeep : ∀ H : Subgroup G, Stable D.S H → D.W N' ≤ H →
      CntLe (fixSet (D.W (1 + D.c)) H D.S) H (r ^ D.c) := fun H hS hH => by
    obtain ⟨f, hf, hf'⟩ := D.deep_bound (N := N') N (1 + D.c) hj H (by omega) hS hH
    refine hf.mono (le_trans ?_ (D.relIndex_add_le hr N' D.c))
    have h0 := relIndex_ne_zero_of_le (D.relIndex_ne_zero' (show 1 + D.c ≤ N' + D.c by omega))
      (inf_le_right : H ⊓ D.W (1 + D.c) ≤ _)
    have e := Subgroup.relIndex_mul_relIndex (D.W (N' + D.c)) _ _
      ((le_inf ((D.anti (Nat.le_add_right _ _)).trans hH) (D.anti (by omega))).trans (D.le_K hj))
      (D.K_le hj)
    refine Nat.le_of_mul_le_mul_right (hf'.trans ?_) (Nat.pos_of_ne_zero h0)
    rw [← e] at h0 ⊢
    rw [mul_comm]
    exact Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)))
  have h1 : CntLe (fixSet (D.W 1) H D.S) (D.W (1 + D.c) ⊔ H ⊓ D.W 1 : Subgroup G) (r ^ D.c) :=
    ((cntLe_relIndex (X := fixSet (D.W 1) H D.S) (fun _ hx => hx.1) (D.relIndex_add_ne_zero 1 D.c)).mono
      (D.relIndex_add_le hr 1 D.c)).of_subset le_rfl fun _ hx => Subgroup.mem_sup_left hx
  rw [two_mul, pow_add]
  exact D.step (Nat.le_add_right _ _) hS h1 fun z hz => hdeep _ (stable_conjS hS hz)
    (D.le_conjS (D.anti (Nat.zero_le _) hz.1) hN')

end Graded

end

end LevelTheory
