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

public import QuaternionKernel.Tori.Core

/-!
# Almost strong approximation in norm-one tori
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain Filter Topology

namespace Inputs.Tor

open QuaternionKernel
open QuaternionKernel.Algebra (emb finite_norm_ne_one)

noncomputable section

open Classical

theorem exists_rep {K : Type} [Field K] [NumberField K] {b : K} (hb : b ≠ 0) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ IsSquare (b * a) := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  have hs' : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  have hs'' : algebraMap (𝓞 K) K s ≠ 0 := QuaternionKernel.Squares.coe_ne_zero' hs'
  refine ⟨a * s, mul_ne_zero ha hs', algebraMap (𝓞 K) K a, ?_⟩
  change _ * algebraMap (𝓞 K) K (a * s) = _
  rw [map_mul]; field_simp

theorem norm_of_hom {F : Type} [Field F] {d a b : F} {r : Quat a b} (h0 : r.re = 0)
    (hr : r * r = algebraMap F _ d) {z : QA d} {g : SL1 a b} (h : hom hr z = g.val) :
    z.norm = 1 := by rw [← nrd_hom h0 hr, h, g.norm_eq]

theorem hom_comm {F : Type} [Field F] {d a b : F} {r : Quat a b}
    (hr : r * r = algebraMap F _ d) (z : QA d) : hom hr z * r = r * hom hr z := by
  have : hom hr ⟨0, 1⟩ = r := by rw [hom_apply]; simp
  have h := congrArg (hom hr) (mul_comm z ⟨0, 1⟩)
  rwa [map_mul, map_mul, this] at h

theorem torusApprox (hR : RayBound) (Z : Setup) (hB : Bg Z) : TorusApprox Z := by
  intro F P0
  have hram : {v : QuaternionKernel.Place Z.k | Z.Ram v}.Finite := hB.ord.finite_ram
  obtain ⟨V0, hV0, hind⟩ := exists_detect F hB.loc.1 (P0 ∪ Z.S ∪ hram.toFinset)
  set N := 2 * (2 ^ Fintype.card (Option (Fin F.r))).factorial
  refine ⟨V0, N, by positivity, fun v hv => ?_, fun d r hd hr hsq V n t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hV0 v hv
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2, h2⟩
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  have hr : r * r = algebraMap Z.k _ d := hr
  have hd0 : d ≠ 0 := QuaternionKernel.Squares.F_ne_zero
  have h0 := re_root hd hr
  obtain ⟨c, hc0, hc⟩ := exists_rep hd0
  have hind' : ∀ T, ¬ IsSquare ((c * ∏ i ∈ T, fb F i : 𝓞 Z.k) : Z.k) := fun T => by
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul]; exact hind d c hd hsq hc (QuaternionKernel.Squares.coe_ne_zero' hc0) T
  -- places where closeness is imposed
  have hbad := ((finite_norm_ne_one (two_ne_zero (α := Z.k))).union (finite_norm_ne_one hd0)).union
    (QuaternionKernel.Group.finite_not_mem_cpl (QuaternionKernel.Group.isLat_of_isOrder Z.isOrder) r)
  set W := V ∪ hbad.toFinset
  let t' : ∀ v : QuaternionKernel.Place Z.k, Z.Gv v := fun v => if v ∈ V then t v else 1
  have h0v : ∀ v, ((qmap (emb v) r)).re = 0 := fun v => by
    change emb v r.re = 0; rw [h0, map_zero]
  have hrv : ∀ v, (qmap (emb v) r) * (qmap (emb v) r) = algebraMap (Kv v) _ (emb v d) := fun v =>
    root_qmap (emb v) hr
  have hτ : ∀ v, ∃ z : QA (emb v d), hom (hrv v) z = (t' v).val := fun v => by
    refine exists_hom ((map_ne_zero _).2 hd0) (h0v v) (hrv v) ?_
    simp only [t']
    split_ifs with hv
    · exact ht v hv
    · rw [SL1.val_one, one_mul, mul_one]
  choose τ hτ using hτ
  obtain ⟨z, hz, hz1, hz2⟩ := core hR (consistent_fb F) hc0 hc hind' P0 W
    (fun v hv => by
      have : v ∉ hbad.toFinset := fun h => hv (Finset.mem_union_right _ h)
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at this
      exact ⟨by rw [← map_ofNat (emb v) 2]; exact this.1.1, this.1.2⟩)
    τ (fun v _ => norm_of_hom (h0v v) (hrv v) (hτ v))
    (fun v => {p | ∀ g : Z.Gv v, g.val = hom (hrv v) (ofPr p) → Z.InK v n g})
    (fun v _ => exists_inK_near (hrv v) n)
  have key : ∀ v ∈ W, Z.InK v n ((t' v ^ N)⁻¹ * Z.toLoc v (homG h0 hr z hz)) := fun v hv => by
    refine hz1 v hv _ ?_
    rw [SL1.val_mul, SL1.val_inv, QuaternionKernel.Approx.val_pow, ← hτ v]
    change star (hom (hrv v) (τ v) ^ N) * qmap (emb v) (hom hr z) =
      hom (hrv v) (star (τ v ^ N) * bc (emb v) d z)
    rw [map_mul, ← star_hom (h0v v), map_pow, qmap_hom (emb v) hr z]
  refine ⟨homG h0 hr z hz, ?_, fun v hv => ?_, fun v hv hvF => ?_⟩
  · exact hom_comm hr z
  · have := key v (Finset.mem_union_left _ hv)
    simpa only [t', ite_eq_left hv] using this
  · by_cases hW : v ∈ W
    · have := key v hW
      simp only [t', ite_eq_right hv, one_pow, inv_one, one_mul] at this
      exact QuaternionKernel.Group.inK_mono (Nat.zero_le n) this
    · obtain ⟨h1, h2⟩ := hz2 v hW fun h => hvF ⟨mem_places F h.1, h.2⟩
      have hm : (qmap (emb v) r) ∈ Z.Ocomp v := by
        by_contra h
        exact hW (Finset.mem_union_right _ (hbad.mem_toFinset.2 (Or.inr h)))
      exact inK_of_int (hrv v) (z := bc (emb v) d z) hm h1 h2 (qmap_hom (emb v) hr z)

end

end Inputs.Tor

namespace Inputs

/-- The contract `TorusApprox`. -/
theorem torusApprox (hR : RayBound) (Z : QuaternionKernel.Setup) (hB : Bg Z) : TorusApprox Z :=
  Tor.torusApprox hR Z hB

end Inputs
