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

public import QuaternionKernel.Abelian2.Adelic
public import QuaternionKernel.Contracts

/-!
# Proposition 21: the congruence kernel is topologically perfect

Each character of a window extends from the preimage of the part of `K(lev)` outside `Qv`
to `θ⁻¹(K(lev))`, by transfer across the part inside `Qv`, which is a product of pro-`p_v`
groups with `p_v ≠ l`. Restricting the differences `t ↦ φ [s, t]` to `Γ(lev)` gives the
tests that the criterion of Proposition 20 rules out.
-/

@[expose] public section

namespace QuaternionKernel.Abelian2

open Subgroup Ham.Abelian2

variable {Z : Setup} {X : Completion Z} {hc : CongApi Z}

theorem outer_subset_Kout {Qv : Finset (Place Z.k)} {M mfix : Z.Lev} (h : mfix.1 ∣ M.1)
    {x : X.A} (hx : x ∈ (comps X).outer (Klev X hc M) (outSet Qv)) : x ∈ X.Kout Qv mfix := by
  intro v
  split_ifs with hv
  · exact (comps X).mem_trivOn.1 hx.2 v (mem_outSet.2 hv)
  · exact hc.anti v.1 _ _ _ (expo_mono v.1 M.2.1 h) (hx.1 v)

/-- A shallow element is wide on the kernel. -/
theorem wideKer_of_window (hE : Ext X.θ (emb X) (Ktop X hc)) {l : ℕ}
    {Qv : Finset (Place Z.k)} {mfix : Z.Lev} {C₁ R : ℝ} (w : AbWindow X l Qv mfix C₁ R)
    {s : Z.Gamma} (hs : ∃ v ∈ Qv, Shallow v s) :
    WideKer X.θ l (Klev X hc w.lev) ((comps X).outer (Klev X hc w.lev) (outSet Qv))
      (Crit.width R) (emb X s) := by
  obtain ⟨y, hyY, hon⟩ := w.rank s hs
  choose φ hφ hφy using fun i => w.ext (y i) (hyY i)
  have hsub : ∀ x ∈ (comps X).outer (Klev X hc w.lev) (outSet Qv), x ∈ X.Kout Qv mfix :=
    fun _ => outer_subset_Kout ((dvd_mul_right _ _).trans w.dvd_lev)
  refine ⟨φ, fun i => ?_, fun v => ?_⟩
  · have h1 : (1 : X.E) ∈ X.θ ⁻¹' X.Kout Qv mfix := hsub _ (by rw [map_one]; exact one_mem _)
    obtain ⟨U, hU, hUφ⟩ := hE.exists_open_ker h1 (hφ i).1 (hφ i).2
    refine ⟨fun a ha b hb => (hφ i).1 a (hsub _ ha) b (hsub _ hb),
      ⟨U, hU, fun u hu h => hUφ u hu (hsub _ h)⟩, fun x hx c hcC => ?_⟩
    rw [hφy i ⟨c, hcC⟩]
    exact (hφy i (X.cj x ⟨c, hcC⟩)).trans (w.fixes _ (hyY i) x hx _)
  · obtain ⟨c, rfl⟩ := hon v
    refine ⟨c, c.2, fun i => ?_⟩
    change φ i (X.cj (X.ofG s) c) - φ i c = _
    rw [hφy, hφy]

/-- **Proposition 21.** The congruence kernel is topologically perfect. -/
theorem abelian2 : QuaternionKernel.Contract.Abelian2 := by
  intro hab Z hZ hgroup hloc hdet B X m hm hcrit
  by_contra hnp
  obtain ⟨l, Qv, mfix, C₁, R₀, hl, hQ, hlQ, -, hC₁, hwin⟩ :=
    hab Z hZ hgroup hloc hdet B X m hm hnp
  have hc := hgroup.2.2.2.1
  have api := hgroup.2.2.2.2 X
  have hE := ext_of_api (hc := hc) api
  obtain ⟨R₁, hR₁⟩ := hE.no_window (hcrit Qv hQ) hl hC₁ (C₈ := C₁ * (4 : ℕ))
    (by push_cast; linarith)
  set R := max (max R₀ R₁) 1
  have hR : (1 : ℝ) ≤ R := le_max_right _ _
  obtain ⟨w⟩ := hwin R ((le_max_left _ _).trans (le_max_left _ _))
  refine hR₁ R ((le_max_right _ _).trans (le_max_left _ _)) ⟨w.lev, _, _, _,
    split_Klev hl (fun v hv => nonempty_splitLoc hloc (hQ.2.1 v hv)) hlQ
      ((dvd_mul_left _ _).trans w.dvd_lev), w.lev_le, ?_, ?_⟩
  · rw [comap_Klev api]
    exact index_le_rpow (zero_le_one.trans hR) (Nat.cast_nonneg _)
      (by exact_mod_cast (api.cong_subgroup w.lev).2.2) w.lev_le
  · rintro t ⟨ht, s, hts, hs⟩
    exact ⟨(api.mem_cong _ t).1 ht, s, Commute.symm hts, wideKer_of_window hE w hs⟩

end QuaternionKernel.Abelian2
