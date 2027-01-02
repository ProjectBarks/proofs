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

public import SuperApproximation.Shared.Definitions
public import SuperApproximation.Expansion.Mixing

/-!
# Reduction modulo `q` as a group homomorphism

`sint q₀` is the ring `ℤ[1/q₀]` inside `ℚ`, `glS q₀ d` the group `GL_d(ℤ[1/q₀])`, and
`redHom` the reduction map to `GL_d(ℤ/qℤ)`. `superApprox_iff` restates `SuperApprox` in terms
of the finite groups `Q Ω q₀ hΩ q hq`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {q₀ q d : ℕ}

theorem inSInt_of_dvd {x : ℚ} {n : ℤ} {m : ℕ} (hm : ∃ k, m ∣ q₀ ^ k) (hm0 : m ≠ 0)
    (h : x * m = n) : InSInt q₀ x := by
  obtain ⟨k, hk⟩ := hm
  have : x = Rat.divInt n m := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hm0)]; exact_mod_cast h
  refine ⟨k, dvd_trans ?_ hk⟩
  rw [this]
  exact_mod_cast Rat.den_dvd n m

/-- The ring `ℤ[1/q₀]`. -/
def sint (q₀ : ℕ) : Subring ℚ where
  carrier := {x | InSInt q₀ x}
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by rw [pow_add]; exact (Rat.mul_den_dvd x y).trans (mul_dvd_mul hk hl)⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by rw [pow_add]; exact (Rat.add_den_dvd x y).trans (mul_dvd_mul hk hl)⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩

theorem mem_sint {x : ℚ} : x ∈ sint q₀ ↔ InSInt q₀ x := Iff.rfl

theorem coprime_den {x : ℚ} (hx : InSInt q₀ x) (hq : q.Coprime q₀) : x.den.Coprime q := by
  obtain ⟨k, hk⟩ := hx
  exact (Nat.Coprime.coprime_dvd_left hk (Nat.Coprime.pow_left k hq.symm))

theorem num_eq (x : ℚ) : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm

/-- Characterization of `ratMod`. -/
theorem ratMod_eq_iff {x : ℚ} (hx : x.den.Coprime q) (y : ZMod q) :
    ratMod q x = y ↔ (x.num : ZMod q) = y * x.den := by
  have h := ZMod.coe_mul_inv_eq_one x.den hx
  unfold ratMod
  constructor
  · rintro rfl; rw [mul_assoc, mul_comm _ (x.den : ZMod q), h, mul_one]
  · intro e; rw [e, mul_assoc, h, mul_one]

/-- If `x * m = n` with `m` prime to `q`, then `ratMod q x * m = n`. -/
theorem ratMod_mul {x : ℚ} (hx : x.den.Coprime q) {n : ℤ} {m : ℕ} (h : x * m = n) :
    ratMod q x * m = n := by
  have e : x.num * m = n * x.den := by
    have : ((x.num * m : ℤ) : ℚ) = ((n * x.den : ℤ) : ℚ) := by
      push_cast; rw [num_eq, ← h]; ring
    exact_mod_cast this
  have e' := congrArg (Int.cast : ℤ → ZMod q) e
  push_cast at e'
  rw [(ratMod_eq_iff hx _).1 rfl] at e'
  have hu : IsUnit (x.den : ZMod q) := (ZMod.unitOfCoprime x.den hx).isUnit
  exact hu.mul_right_cancel (by rw [← e']; ring)

theorem ratMod_eq_of {x : ℚ} (hx : x.den.Coprime q) {n : ℤ} {m : ℕ} (hm : m.Coprime q)
    (h : x * m = n) {y : ZMod q} (hy : y * m = n) : ratMod q x = y :=
  (ZMod.unitOfCoprime m hm).isUnit.mul_right_cancel ((ratMod_mul hx h).trans hy.symm)

/-- Reduction `ℤ[1/q₀] → ℤ/qℤ`. -/
def sintMod (hq : q.Coprime q₀) : sint q₀ →+* ZMod q where
  toFun x := ratMod q x
  map_one' := by simp [ratMod]
  map_zero' := by simp [ratMod]
  map_mul' x y := by
    have hx := coprime_den x.2 hq
    have hy := coprime_den y.2 hq
    refine ratMod_eq_of (n := (x : ℚ).num * (y : ℚ).num) (coprime_den (x * y).2 hq)
      (Nat.Coprime.mul_left hx hy) ?_ ?_
    · push_cast; rw [num_eq, num_eq]; ring
    · push_cast; rw [← ratMod_mul hx (num_eq _).symm, ← ratMod_mul hy (num_eq _).symm]; ring
  map_add' x y := by
    have hx := coprime_den x.2 hq
    have hy := coprime_den y.2 hq
    refine ratMod_eq_of (n := (x : ℚ).num * (y : ℚ).den + (y : ℚ).num * (x : ℚ).den)
      (coprime_den (x + y).2 hq) (Nat.Coprime.mul_left hx hy) ?_ ?_
    · push_cast; rw [num_eq, num_eq]; ring
    · push_cast; rw [← ratMod_mul hx (num_eq _).symm, ← ratMod_mul hy (num_eq _).symm]; ring

theorem sintMod_apply (hq : q.Coprime q₀) (x : sint q₀) : sintMod hq x = ratMod q x := rfl

/-- `GL_d(ℤ[1/q₀])` as a subgroup of `GL_d(ℚ)`. -/
def glS (q₀ d : ℕ) : Subgroup (GL (Fin d) ℚ) where
  carrier := {g | InGL q₀ g}
  one_mem' i j := by
    simp only [inv_one, Units.val_one, Matrix.one_apply, and_self]
    split_ifs
    exacts [(sint q₀).one_mem, (sint q₀).zero_mem]
  mul_mem' {g h} hg hh := by
    have key : ∀ A B : Matrix (Fin d) (Fin d) ℚ, (∀ i j, A i j ∈ sint q₀) →
        (∀ i j, B i j ∈ sint q₀) → ∀ i j, (A * B) i j ∈ sint q₀ := fun A B hA hB i j => by
      rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hA i k) (hB k j)
    intro i j
    rw [_root_.mul_inv_rev]
    exact ⟨key _ _ (fun i j => (hg i j).1) (fun i j => (hh i j).1) i j,
      key _ _ (fun i j => (hh i j).2) (fun i j => (hg i j).2) i j⟩
  inv_mem' hg i j := ⟨(hg i j).2, by rw [inv_inv]; exact (hg i j).1⟩

theorem gen_le {Ω : Finset (GL (Fin d) ℚ)} (hΩ : ∀ g ∈ Ω, InGL q₀ g) : gen Ω ≤ glS q₀ d :=
  (Subgroup.closure_le _).2 hΩ

/-- A matrix over `ℤ[1/q₀]` as a matrix over the subring. -/
def liftMat (A : Matrix (Fin d) (Fin d) ℚ) (hA : ∀ i j, A i j ∈ sint q₀) :
    Matrix (Fin d) (Fin d) (sint q₀) := Matrix.of fun i j => ⟨A i j, hA i j⟩

theorem liftMat_map (A : Matrix (Fin d) (Fin d) ℚ) (hA : ∀ i j, A i j ∈ sint q₀) :
    (liftMat A hA).map (sint q₀).subtype = A := rfl

theorem red_mul (hq : q.Coprime q₀) {g h : GL (Fin d) ℚ} (hg : g ∈ glS q₀ d)
    (hh : h ∈ glS q₀ d) : red q (g * h) = red q g * red q h := by
  have := congrArg (·.map (sintMod hq)) (show liftMat ((g * h : GL (Fin d) ℚ) : Matrix _ _ ℚ)
      (fun i j => ((glS q₀ d).mul_mem hg hh i j).1) =
      liftMat (g : Matrix _ _ ℚ) (fun i j => (hg i j).1) *
        liftMat (h : Matrix _ _ ℚ) (fun i j => (hh i j).1) from
    Matrix.map_injective Subtype.val_injective (by
      change _ = (RingHom.mapMatrix (sint q₀).subtype) _
      rw [map_mul]; rfl))
  rw [Matrix.map_mul] at this
  exact this

theorem red_one : red q (1 : GL (Fin d) ℚ) = 1 := by
  ext i j
  simp only [red, Units.val_one, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp [ratMod]

/-- Reduction modulo `q` on a subgroup of `GL_d(ℤ[1/q₀])`. -/
def redHom {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d) (hq : q.Coprime q₀) :
    Γ →* GL (Fin d) (ZMod q) :=
  MonoidHom.toHomUnits
    { toFun := fun g => red q (g : GL (Fin d) ℚ)
      map_one' := red_one
      map_mul' := fun g h => red_mul hq (hΓ g.2) (hΓ h.2) }

theorem redHom_coe {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d) (hq : q.Coprime q₀)
    (g : Γ) : (redHom hΓ hq g : Matrix (Fin d) (Fin d) (ZMod q)) = red q (g : GL (Fin d) ℚ) :=
  rfl

/-! ### The finite quotients -/

section Quot

variable {Ω : Finset (GL (Fin d) ℚ)} (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hq : q.Coprime q₀)

/-- `π_q(Γ)` as a group. -/
abbrev Q : Type := (redHom (gen_le hΩ) hq).range

/-- `π_q : Γ → π_q(Γ)`. -/
def proj : gen Ω →* Q hΩ hq := (redHom (gen_le hΩ) hq).rangeRestrict

theorem proj_surjective : Function.Surjective (proj hΩ hq) :=
  MonoidHom.rangeRestrict_surjective _

/-- The underlying matrix of a vertex. -/
def mat (x : Q hΩ hq) : Matrix (Fin d) (Fin d) (ZMod q) := (x : GL (Fin d) (ZMod q))

theorem mat_injective : Function.Injective (mat hΩ hq) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem mat_mul (x y : Q hΩ hq) : mat hΩ hq (x * y) = mat hΩ hq x * mat hΩ hq y := rfl

theorem range_mat : Set.range (mat hΩ hq) = vertices Ω q := by
  ext A
  constructor
  · rintro ⟨⟨_, g, rfl⟩, rfl⟩
    exact ⟨g, g.2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨proj hΩ hq ⟨g, hg⟩, rfl⟩

instance [NeZero q] : Fintype (Q hΩ hq) := Fintype.ofFinite _

/-- The generators viewed in `Γ`. -/
def gens (Ω : Finset (GL (Fin d) ℚ)) : Finset (gen Ω) :=
  Ω.attach.image fun s => ⟨s.1, Subgroup.subset_closure s.2⟩

theorem mem_gens {g : gen Ω} : g ∈ gens Ω ↔ (g : GL (Fin d) ℚ) ∈ Ω := by
  simp only [gens, mem_image, mem_attach, true_and]
  exact ⟨by rintro ⟨s, rfl⟩; exact s.2, fun h => ⟨⟨g, h⟩, rfl⟩⟩

theorem card_gens : #(gens Ω) = #Ω := by
  rw [gens, card_image_of_injective, card_attach]
  intro a b h
  exact Subtype.ext (congrArg (fun g : gen Ω => (g : GL (Fin d) ℚ)) h)

theorem inv_mem_gens (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) : ∀ g ∈ gens Ω, g⁻¹ ∈ gens Ω :=
  fun g hg => mem_gens.2 (hs _ (mem_gens.1 hg))

variable [NeZero q]

/-- The generators `π_q(Ω)`. -/
def qgens : Finset (Q hΩ hq) := (gens Ω).image (proj hΩ hq)

/-- The law of one step of the walk on `π_q(Γ)`. -/
def qlaw : Q hΩ hq → ℝ := push (gens Ω) (proj hΩ hq)

theorem image_qgens : mat hΩ hq '' (qgens hΩ hq) = labels Ω q := by
  ext A
  simp only [qgens, coe_image, Set.mem_image, mem_coe, mem_gens]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, Subgroup.subset_closure hg⟩, hg, rfl⟩, rfl⟩

theorem card_boundary (A : Finset (Q hΩ hq)) :
    (SuperApproximation.boundary (labels Ω q) (A.image (mat hΩ hq))).ncard =
      boundary (qgens hΩ hq) A := by
  have hinj := mat_injective hΩ hq
  set B := (A ×ˢ qgens hΩ hq).filter fun e => e.2 * e.1 ∉ A with hB
  have h1 : boundary (qgens hΩ hq) A = #B := by
    rw [hB, card_filter, sum_product_right]
    simp [boundary, card_filter]
  have h2 : SuperApproximation.boundary (labels Ω q) (A.image (mat hΩ hq)) =
      Prod.map (mat hΩ hq) (mat hΩ hq) '' B := by
    ext ⟨x, s⟩
    simp only [SuperApproximation.boundary, Set.mem_ofPred_eq, mem_image, ← image_qgens hΩ hq,
      Set.mem_image, mem_coe, hB, coe_filter, mem_product, Prod.map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨s, hs, rfl⟩, hn⟩
      exact ⟨x, s, ⟨⟨hx, hs⟩, fun h => hn ⟨_, h, rfl⟩⟩, rfl, rfl⟩
    · rintro ⟨x, s, ⟨⟨hx, hs⟩, hn⟩, rfl, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ⟨s, hs, rfl⟩, ?_⟩
      rintro ⟨y, hy, e⟩
      exact hn (hinj (e.trans (mat_mul hΩ hq s x).symm) ▸ hy)
  rw [h1, h2, Set.ncard_image_of_injective _ (hinj.prodMap hinj), Set.ncard_coe_finset]

theorem card_Q : Fintype.card (Q hΩ hq) = (vertices Ω q).ncard := by
  rw [← range_mat hΩ hq, Set.ncard_range_of_injective (mat_injective hΩ hq),
    Nat.card_eq_fintype_card]

/-- The condition defining super-approximation at one modulus. -/
theorem cayleyExpands_iff (c : ℝ) :
    CayleyExpands (qgens hΩ hq) c ↔
      ∀ A : Finset (Matrix (Fin d) (Fin d) (ZMod q)),
        (A : Set _) ⊆ vertices Ω q → A.Nonempty → 2 * A.card ≤ (vertices Ω q).ncard →
          c * A.card ≤ (SuperApproximation.boundary (labels Ω q) A).ncard := by
  have hinj := mat_injective hΩ hq
  constructor
  · intro H A hA _ hc
    obtain ⟨A', rfl⟩ : ∃ A' : Finset (Q hΩ hq), A'.image (mat hΩ hq) = A := by
      refine ⟨univ.filter fun x => mat hΩ hq x ∈ A, ?_⟩
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun ha => ?_⟩
      obtain ⟨x, rfl⟩ := (range_mat hΩ hq).symm ▸ hA ha
      exact ⟨x, ha, rfl⟩
    rw [card_image_of_injective _ hinj, ← card_Q hΩ hq] at hc
    rw [card_image_of_injective _ hinj, card_boundary]
    exact H A' hc
  · intro H A hc
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    have := H (A.image (mat hΩ hq)) (by
      rw [← range_mat hΩ hq, coe_image]; exact Set.image_subset_range _ _) (hA.image _)
      (by rwa [card_image_of_injective _ hinj, ← card_Q hΩ hq])
    rwa [card_image_of_injective _ hinj, card_boundary] at this

end Quot

theorem superApprox_iff {Ω : Finset (GL (Fin d) ℚ)} (hΩ : ∀ g ∈ Ω, InGL q₀ g) :
    SuperApprox q₀ Ω ↔ ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ hq : q.Coprime q₀,
      CayleyExpands (qgens hΩ hq) c :=
  exists_congr fun c => and_congr_right fun _ =>
    ⟨fun H q _ hq => (cayleyExpands_iff hΩ hq c).2 (H q (NeZero.pos q) hq),
     fun H q h0 hq => haveI : NeZero q := ⟨h0.ne'⟩; (cayleyExpands_iff hΩ hq c).1 (H q hq)⟩

end

end Expansion
