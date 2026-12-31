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

public import Fried.Final.Orient
public import Fried.Thurston.Conj

/-! Calculus of locally affine maps of the plane and of flat structures. -/

@[expose] public section

namespace Fried.Thurston

open Set Filter Topology Matrix

theorem act_zero (M : Mat2) : act M 0 = 0 := by ext <;> simp [act]

theorem act_smul_left (c : ℝ) (M : Mat2) (p : Plane) : act (c • M) p = c • act M p := by
  ext <;> simp [act] <;> ring

theorem affNear_comp {g h : Plane → Plane} {M N : Mat2} {p : Plane}
    (hg : AffineNear g M (h p)) (hh : AffineNear h N p) : AffineNear (fun q => g (h q)) (M * N) p := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨d, hd⟩ := hh
  have ht : Tendsto h (𝓝 p) (𝓝 (h p)) := by
    have : Tendsto (fun q => act N q + d) (𝓝 p) (𝓝 (act N p + d)) :=
      ((continuous_act N).add continuous_const).tendsto p
    rw [hd.self_of_nhds]
    exact this.congr' (hd.mono fun _ e => e.symm)
  refine ⟨act M d + c, ?_⟩
  filter_upwards [hd, ht.eventually hc] with q h1 h2
  rw [h2, h1, act_add, act_mul, add_assoc]

theorem affNear_congr {g h : Plane → Plane} {M : Mat2} {p : Plane} (hg : AffineNear g M p)
    (e : ∀ᶠ q in 𝓝 p, h q = g q) : AffineNear h M p := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, (e.and hc).mono fun _ h => h.1.trans h.2⟩

theorem affNear_act (M : Mat2) (p : Plane) : AffineNear (act M) M p :=
  ⟨0, Eventually.of_forall fun _ => (add_zero _).symm⟩

theorem affNear_id (p : Plane) : AffineNear id 1 p :=
  ⟨0, Eventually.of_forall fun _ => by simp [act_one]⟩

/-- Near `p`, `g` is `±M + c`. -/
def AffPM (g : Plane → Plane) (M : Mat2) (p : Plane) : Prop :=
  AffineNear g M p ∨ AffineNear g (-M) p

theorem AffPM.comp {g h : Plane → Plane} {M N : Mat2} {p : Plane}
    (hg : AffPM g M (h p)) (hh : AffPM h N p) : AffPM (fun q => g (h q)) (M * N) p := by
  rcases hg with hg | hg <;> rcases hh with hh | hh
  · exact Or.inl (affNear_comp hg hh)
  · exact Or.inr (by simpa using affNear_comp hg hh)
  · exact Or.inr (by simpa using affNear_comp hg hh)
  · exact Or.inl (by simpa using affNear_comp hg hh)

theorem AffPM.congr {g h : Plane → Plane} {M : Mat2} {p : Plane} (hg : AffPM g M p)
    (e : ∀ᶠ q in 𝓝 p, h q = g q) : AffPM h M p :=
  hg.imp (affNear_congr · e) (affNear_congr · e)

theorem AffPM.neg {g : Plane → Plane} {M : Mat2} {p : Plane} (hg : AffPM g (-M) p) :
    AffPM g M p := by
  rw [AffPM, neg_neg] at hg; exact hg.symm

section Charts
variable {X : Type} [TopologicalSpace X]

theorem eventually_target (c : Chart X) {x : X} (hx : x ∈ c.source) :
    ∀ᶠ q in 𝓝 (c x), q ∈ c.target := c.open_target.mem_nhds (c.map_source hx)

theorem tendsto_symm (c : Chart X) {x : X} (hx : x ∈ c.source) :
    Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
  have := c.continuousAt_symm (c.map_source hx)
  rwa [ContinuousAt, c.left_inv hx] at this

theorem eventually_source (c : Chart X) {x : X} (hx : x ∈ c.source) {g : Plane → X} {p : Plane}
    (hg : Tendsto g (𝓝 p) (𝓝 x)) : ∀ᶠ q in 𝓝 p, g q ∈ c.source :=
  hg.eventually (c.open_source.mem_nhds hx)

end Charts

end Fried.Thurston
