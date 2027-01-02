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

public import SuperApproximation.Expansion.Tower
public import SuperApproximation.Expansion.Reduction

/-!
# The tower of congruence quotients

`congTower hΓ` is the family of reductions modulo all `q` prime to `q₀` of a subgroup
`Γ ≤ GL_d(ℤ[1/q₀])`. `superApprox_of_growth` deduces `SuperApprox q₀ Ω` from growth of heavy
sets and a multiplicity bound.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {q₀ q r d : ℕ}

theorem red_eq_one_of_dvd (hq : q.Coprime q₀) (hr : r ∣ q) {g : GL (Fin d) ℚ}
    (hg : g ∈ glS q₀ d) (h : red q g = 1) : red r g = 1 := by
  have hr' : r.Coprime q₀ := Nat.Coprime.coprime_dvd_left hr hq
  have key : ∀ x : sint q₀, sintMod hr' x = ZMod.castHom hr (ZMod r) (sintMod hq x) := by
    intro x
    have hx := coprime_den x.2 hq
    refine (ratMod_eq_of (coprime_den x.2 hr') (Nat.Coprime.coprime_dvd_right hr hx)
      (num_eq x).symm ?_)
    have := congrArg (ZMod.castHom hr (ZMod r)) ((ratMod_eq_iff hx _).1 rfl)
    rw [map_mul, map_intCast, map_natCast] at this
    exact this.symm
  rw [← red_one (q := q) (d := d)] at h
  rw [← red_one (q := r) (d := d)]
  ext i j
  let a : sint q₀ := ⟨_, (hg i j).1⟩
  let b : sint q₀ := ⟨_, ((glS q₀ d).one_mem i j).1⟩
  have hab : sintMod hq a = sintMod hq b := congrFun (congrFun h i) j
  change sintMod hr' a = sintMod hr' b
  rw [key, key b, hab]

variable {Γ : Subgroup (GL (Fin d) ℚ)}

theorem redHom_eq_one_iff (hΓ : Γ ≤ glS q₀ d) (hq : q.Coprime q₀) (g : Γ) :
    redHom hΓ hq g = 1 ↔ red q (g : GL (Fin d) ℚ) = 1 := Units.ext_iff

instance [NeZero q] (hΓ : Γ ≤ glS q₀ d) (hq : q.Coprime q₀) :
    Fintype (redHom hΓ hq).range := Fintype.ofFinite _

/-- The reduction of `Γ` modulo `q`. -/
def congQuot (hΓ : Γ ≤ glS q₀ d) (q : ℕ) [NeZero q] (hq : q.Coprime q₀) : FQuot Γ :=
  { G := (redHom hΓ hq).range
    π := (redHom hΓ hq).rangeRestrict
    surj := MonoidHom.rangeRestrict_surjective _ }

theorem mem_ker_congQuot (hΓ : Γ ≤ glS q₀ d) [NeZero q] (hq : q.Coprime q₀) (g : Γ) :
    g ∈ (congQuot hΓ q hq).π.ker ↔ red q (g : GL (Fin d) ℚ) = 1 :=
  Subtype.ext_iff.trans (redHom_eq_one_iff hΓ hq g)

/-- The congruence quotients of `Γ` for moduli in a divisor-closed set `S` of positive
integers prime to `q₀`. -/
def congTowerOn (hΓ : Γ ≤ glS q₀ d) (S : Set ℕ) (hS : ∀ q ∈ S, 0 < q ∧ q.Coprime q₀)
    (hcl : ∀ q ∈ S, ∀ r, r ∣ q → r ∈ S) : Tower Γ where
  mods := S
  pos q hq := (hS q hq).1
  dvd_mem := hcl
  quot q := @dite _ (q ∈ S) (Classical.propDecidable _)
    (fun h => @congQuot _ _ _ hΓ q ⟨(hS q h).1.ne'⟩ (hS q h).2) fun _ => FQuot.triv Γ
  ker_le q hq r hr g hg := by
    have hr' := hcl q hq r hr
    rw [dite_eq_left hq] at hg
    rw [dite_eq_left hr']
    have : NeZero q := ⟨(hS q hq).1.ne'⟩
    have : NeZero r := ⟨(hS r hr').1.ne'⟩
    exact (mem_ker_congQuot hΓ _ g).2
      (red_eq_one_of_dvd (hS q hq).2 hr (hΓ g.2) ((mem_ker_congQuot hΓ _ g).1 hg))

/-- The congruence quotients of `Γ` for all positive moduli prime to `q₀`. -/
def congTower (hΓ : Γ ≤ glS q₀ d) : Tower Γ :=
  congTowerOn hΓ {q | 0 < q ∧ q.Coprime q₀} (fun _ h => h) fun _ hq _ hr =>
    ⟨Nat.pos_of_dvd_of_pos hr hq.1, Nat.Coprime.coprime_dvd_left hr hq.2⟩

theorem congTowerOn_quot (hΓ : Γ ≤ glS q₀ d) {S : Set ℕ} (hS : ∀ q ∈ S, 0 < q ∧ q.Coprime q₀)
    (hcl : ∀ q ∈ S, ∀ r, r ∣ q → r ∈ S) [NeZero q] (h : q ∈ S) :
    (congTowerOn hΓ S hS hcl).quot q = congQuot hΓ q (hS q h).2 :=
  dite_eq_left h

theorem card_congQuot_le (hΓ : Γ ≤ glS q₀ d) [NeZero q] (hq : q.Coprime q₀) :
    Fintype.card (congQuot hΓ q hq).G ≤ q ^ (d * d) := by
  have hinj : Function.Injective fun x : (redHom hΓ hq).range =>
      (fun i j => ((x : GL (Fin d) (ZMod q)) : Matrix (Fin d) (Fin d) (ZMod q)) i j :
        Fin d → Fin d → ZMod q) := fun x y h => Subtype.ext (Units.ext h)
  have := @Fintype.card_le_of_injective _ _ (congQuot hΓ q hq).fin _ _ hinj
  simpa [pow_mul] using this

theorem card_congTowerOn_le (hΓ : Γ ≤ glS q₀ d) {S : Set ℕ}
    (hS : ∀ q ∈ S, 0 < q ∧ q.Coprime q₀) (hcl : ∀ q ∈ S, ∀ r, r ∣ q → r ∈ S) (h : q ∈ S) :
    Fintype.card ((congTowerOn hΓ S hS hcl).quot q).G ≤ q ^ (d * d) := by
  have : NeZero q := ⟨(hS q h).1.ne'⟩
  rw [congTowerOn_quot hΓ hS hcl h]
  exact card_congQuot_le hΓ _

variable {Ω : Finset (GL (Fin d) ℚ)}

theorem closure_gens : Subgroup.closure ((gens Ω : Finset (gen Ω)) : Set (gen Ω)) = ⊤ := by
  have : ((gens Ω : Finset (gen Ω)) : Set (gen Ω)) = Subtype.val ⁻¹' (Ω : Set _) := by
    ext g; exact mem_gens
  rw [this]
  exact Subgroup.closure_closure_coe_preimage

theorem gap_of_eq {Δ : Type} [Group Δ] {F F' : FQuot Δ} (e : F = F') {Ω : Finset Δ} {c : ℝ}
    (h : Gap (push Ω F.π) c) : Gap (push Ω F'.π) c := e ▸ h

theorem gap_congQuot [NeZero q] {Ω : Finset Γ} {c : ℝ} {F : FQuot Γ} (hΓ : Γ ≤ glS q₀ d)
    (hq : q.Coprime q₀) (e : F = congQuot hΓ q hq) (h : Gap (push Ω F.π) c) :
    Gap (push Ω (redHom hΓ hq).rangeRestrict) c := gap_of_eq e h

/-- Super-approximation from growth of heavy sets and a multiplicity bound for new
representations of the congruence quotients. -/
theorem superApprox_of_growth (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hne : Ω.Nonempty)
    (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hmult : (congTower (gen_le hΩ)).MultBound δ)
    (hgrow : (congTower (gen_le hΩ)).Growth (gens Ω)) : SuperApprox q₀ Ω := by
  have hne' : (gens Ω).Nonempty := card_pos.1 (card_gens (Ω := Ω) ▸ hne.card_pos)
  obtain ⟨c, hc, H⟩ := Tower.gap_of_growth hne' (inv_mem_gens hs) closure_gens hδ hmult _
    (fun q hq => card_congTowerOn_le _ _ _ hq) hgrow
  refine (superApprox_iff hΩ).2 ⟨c / 2, by positivity, fun q _ hq => ?_⟩
  have hmem : q ∈ (congTower (gen_le hΩ)).mods := ⟨NeZero.pos q, hq⟩
  exact expands_of_gap_push hne' (proj hΩ hq) hc.le
    (gap_congQuot _ hq (congTowerOn_quot _ _ _ hmem) (H q hmem))

end

end Expansion
