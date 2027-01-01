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

public import TernaryKernel.Abelian.Site
public import TernaryKernel.Abelian.Exist

/-!
# Exclusion of abelian layers
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel CoreLib Filter Topology

noncomputable section

namespace AB

variable {Z : Setup} {Cx : Ctx Z} {l : ℕ} [Fact l.Prime]

/-- Move the data of a place to another level. -/
def ASite.shift {S : Site Cx} (D : ASite S l) {m : ℕ} (hm : m ≠ 0) :
    ASite (Cx := Cx) ⟨relevel S.d hm⟩ l :=
  ⟨D.y, D.b, D.seed, D.a, D.a_pos, D.n, D.ha, D.hout, D.hext, D.hp⟩

theorem exists_mov (S : Site Cx) (hZ : ¬ Cx.X.InZ (layer (extOf Cx) l) S.v) :
    ∃ g, ∃ y, ρA Cx l (S.inc g) y ≠ y := by
  by_contra h
  push Not at h
  refine hZ ⟨S.d.adm, fun g => exists_lift_centralizing (X := extOf Cx) (l := l)
    fun y => ?_⟩
  have := h (S.e g) y
  change ρA Cx l (Cx.X.incl S.v (S.e.symm (S.e g))) y = y at this
  rwa [MulEquiv.symm_apply_apply] at this

theorem false_of_char {y : Ch Cx l} {c : (extOf Cx).C} (hc : y.1 c ≠ 0) : False := by
  have hl : l.Prime := Fact.out
  have hN : Cx.X.IsLayer (layer (extOf Cx) l) := isLayer
  have hnc : ¬ Cx.X.Central (layer (extOf Cx) l) := fun h =>
    hc ((mem_layer (X := extOf Cx) (l := l) (c := c)).1 ((Cx.nocentral Cx.X _ hN h).ge c.2) y)
  obtain ⟨d, hd, hZ⟩ := Cx.exists_datum' hN hnc hl.ne_zero
  have hp : (d.v.prime : ZMod l) ≠ 0 := fun h =>
    d.coprime (by
      rw [hd, (Nat.prime_dvd_prime_iff_eq hl (prime_prime _)).1
        ((ZMod.natCast_eq_zero_iff _ _).1 h)])
  obtain ⟨D⟩ := exists_asite (Cx.site d) hp (exists_mov _ hZ)
  exact false_of_windows Cx.supply (relevel d D.n.2)
    ((D.shift D.n.2).windows fun w hw => (fac_relevel d D.n.2 hw).ge)

end AB

/-- **Exclusion of abelian layers.** -/
theorem abelian : Contract.Abelian := fun _ h X => by
  by_contra hC
  obtain ⟨l, hl, y, c, hc⟩ := AB.exists_char (X := AB.extOf (Ctx.mk' h X)) hC
  have := Fact.mk hl
  exact AB.false_of_char (Cx := Ctx.mk' h X) hc

end

end LayerLib
