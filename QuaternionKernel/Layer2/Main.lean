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

public import QuaternionKernel.Contracts
public import QuaternionKernel.Layer2.Depth

/-!
# The second half of Section 10

A nonabelian layer of the congruence kernel contradicts Proposition 20 at its admissible
set. The abstract argument of `QuaternionKernel.Layer2.Frame.false` is applied to the levels
`m₀ ∏_{v ∈ Qv} v^n`, where `K(m₀)` acts innerly at `i₀`.
-/

@[expose] public section

open NumberField

namespace QuaternionKernel.Layer2

noncomputable section

attribute [local instance] Classical.propDecidable

variable {Z : Setup} {B : Fixed Z} {X : Completion Z} {m : ℕ}

/-- The layer in abstract form. -/
abbrev lyr (L : LayerData B X m) : Lyr X.E X.A :=
  ⟨X.θ, X.surjective_θ, L.Φ, L.nonab, L.I, L.i₀, L.f, L.joint, L.α, L.α_spec⟩

/-- The components of `G(A_S)`. -/
abbrev comps (X : Completion Z) : Comps X.A Z.Out fun v => Z.Gv v.1 :=
  ⟨X.comp, X.incl, X.comp_incl, X.comp_incl_ne, X.ext⟩

/-- The embedding of `Γ` in `Ghat`. -/
abbrev emb (X : Completion Z) : Z.Gamma →* X.E := X.ι.comp Z.Gamma.subtype

theorem one_lt_resCard {k : Type} [Field k] [NumberField k] (v : Place k) :
    1 < resCard v := by
  have h0 : resCard v ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : resCard v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

/-- The local structure in abstract form. -/
def loc {v : Place Z.k} (S : SplitLoc Z v) : Loc (SL2v v) where
  K := S.K
  K_anti := S.K_anti
  sphere := S.sphere
  stable l _ hk _ hy := stable_of_orbit (S.sphere_eq l) hk hy
  q := resCard v ^ 2
  one_lt_q := Nat.one_lt_pow two_ne_zero (one_lt_resCard v)
  card l hl := by rw [← pow_mul]; exact S.sphere_card l hl
  c := 2
  fix := S.sphere_fix
  shallow := SLShallow
  moves := S.sphere_moves
  roots := S.roots

theorem adm_not_mem {v : Place Z.k} (h : B.Adm v) : v ∉ Z.S := fun hv => h.1 (B.S_sub hv)

theorem nonempty_splitLoc (hl : LocalTheory Z) {v : Place Z.k} (h : B.Adm v) :
    Nonempty (SplitLoc Z v) :=
  hl.2 v (adm_not_mem h) (fun hr => h.1 ((B.q₀_sub v (B.ram_sub v hr)).1)) fun h2 => h.1 (B.small v (by
    have : (6 : 𝓞 Z.k) = 3 * 2 := by norm_num
    rw [this]; exact Ideal.mul_mem_left _ _ h2))

/-- `Qv` as a set of places outside `S`. -/
def places (L : LayerData B X m) : Finset Z.Out := L.Qv.subtype (· ∉ Z.S)

theorem mem_places {L : LayerData B X m} {v : Z.Out} : v ∈ places L ↔ v.1 ∈ L.Qv :=
  Finset.mem_subtype

theorem inK_one (hc : CongApi Z) (v : Place Z.k) (n : ℕ) : Z.InK v n 1 := by
  obtain ⟨H, hH, -⟩ := hc.subgroup v n
  exact (hH 1).1 H.one_mem

theorem one_le_absNorm {k : Type} [Field k] [NumberField k] {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) :
    1 ≤ Ideal.absNorm I :=
  Nat.one_le_iff_ne_zero.2 fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)

/-- A nonabelian layer contradicts Proposition 20. -/
theorem false_of_layer (hc : CongApi Z) (api : X.Api) (hl : LocalTheory Z) (hm : 0 < m)
    (L : LayerData B X m) (hcrit : NoCoverFor (Z := Z) L.Qv) : False := by
  let sp : ∀ v : places L, SplitLoc Z v.1.1 := fun v =>
    (nonempty_splitLoc hl (L.adm.2.1 _ (mem_places.1 v.2))).some
  let D := (comps X).decomp (places L) fun v => (sp v).e
  have hcut : ∀ (l : Z.Lev) x, (∀ v : Z.Out, v.1 ∉ L.Qv → Z.InKl v.1 l (X.comp v x)) →
      D.cut x ∈ X.Km l := fun l x hx =>
    (comps X).forall_cut (fun v => Z.InKl v.1 l) (fun v _ => inK_one hc v.1 _)
      fun v hv => hx v fun h => hv (mem_places.2 h)
  obtain ⟨m₀, hm₀⟩ := (X.basisA _).1 ((lyr L).innerAt_mem_nhds X.isOpenMap_θ L.open_inner)
  obtain ⟨K₀, hK₀, -, hnorm⟩ := api.subgroup m₀
  choose lev hlev hin hout using fun n =>
    hc.exists_pow m₀ L.Qv n fun v hv => adm_not_mem (L.adm.2.1 v hv)
  have hsz : ∀ n, ((Ideal.absNorm (lev n).1 : ℕ) : ℝ) =
      (Ideal.absNorm m₀.1 : ℝ) * (Ideal.absNorm (prodV L.Qv) : ℝ) ^ n := fun n => by
    rw [hlev, map_mul, map_pow]; push_cast; rfl
  have hne : Nonempty (places L) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < L.Qv.card by rw [L.adm.1]; exact hm)
    exact ⟨⟨⟨v, adm_not_mem (L.adm.2.1 v hv)⟩, mem_places.2 hv⟩⟩
  refine Frame.false (D := D) (loc := fun v => loc (sp v)) (ι := emb X) hcrit
    { nonempty := hne
      hm := matches_of_dense (lyr L) (emb X) api.compact_C L.f_open
        (L.open_stab.preimage X.continuous_θ) fun c hc' => api.dense ?_
      split := fun x => ?_
      pr_mem := fun g v => ((sp v).mem_K_iff 0 _).2 ((api.mem_gamma _).1 g.2 v)
      Kfix := X.Km m₀
      inner := hm₀
      normal := fun g x hx => ?_
      lev := lev
      H := fun n => Z.cong (lev n)
      fin := fun n => hc.finiteIndex _
      H_out := fun n g hg => hcut _ _ fun v hv => by
        have := (api.mem_cong (lev n) g).1 hg v
        rwa [Setup.InKl, hout n v.1 hv] at this
      H_in := fun n g hg v => (sp v).K_anti (Nat.le_add_left n _) (((sp v).mem_K_iff _ _).2 (by
        have := (api.mem_cong (lev n) g).1 hg v.1
        rwa [Setup.InKl, hin n v.1.1 (mem_places.1 v.2)] at this))
      good_spec := ?_
      B := (Ideal.absNorm m₀.1 : ℝ) ^ 4
      R := (Ideal.absNorm (prodV L.Qv) : ℝ) ^ 4
      R_nonneg := by positivity
      size_le := fun n => ?_
      index_le := fun n => ?_ }
  · change ∀ v : Z.Out, Z.InK v.1 0 (X.comp v (X.θ c))
    rw [show X.θ c = 1 from hc']
    intro v; rw [map_one]; exact inK_one hc v.1 0
  · refine ((comps X).mem_iff_split (places L) (MulAction.stabilizer X.A L.i₀)
      (fun v => Z.InK v.1 0) (fun v hv => L.split v (mem_places.1 hv)) x).trans
      (and_congr_left' ?_)
    exact ⟨fun h v => ((sp v).mem_K_iff 0 _).2 (h v v.2),
      fun h v hv => ((sp ⟨v, hv⟩).mem_K_iff 0 _).1 (h ⟨v, hv⟩)⟩
  · have hk : (D.cut (X.θ (emb X g)))⁻¹ ∈ X.K0 := by
      rw [← map_inv, ← map_inv, ← map_inv]
      exact (comps X).forall_cut (fun v => Z.InK v.1 0) (fun v _ => inK_one hc v.1 0)
        fun v _ => (api.mem_gamma _).1 (g⁻¹).2 v
    have := hnorm _ hk x (by rw [← SetLike.mem_coe, hK₀]; exact hx)
    rwa [inv_inv, ← SetLike.mem_coe, hK₀] at this
  · rintro n t ⟨ht, s, hts, w, hw, hs⟩
    let v : places L := ⟨⟨w, adm_not_mem (L.adm.2.1 w hw)⟩, mem_places.2 hw⟩
    refine ⟨ht, s, hts, v, ?_⟩
    change SLShallow ((sp v).e (X.comp v.1 (X.θ (X.ι s))))
    rw [X.θ_ι]; exact ((sp v).shallow_iff s).2 hs
  · change ((Ideal.absNorm (lev n).1 : ℕ) : ℝ) ≤ _
    rw [pow_right_comm, ← mul_pow, ← hsz]
    exact le_self_pow₀ (Nat.one_le_cast.2 (one_le_absNorm (lev n).2.1)) four_ne_zero
  · rw [pow_right_comm, ← mul_pow, ← hsz]
    exact_mod_cast (api.cong_subgroup (lev n)).2.2

/-- **The second half of Section 10.** -/
theorem layer2 : QuaternionKernel.Contract.Layer2 := fun _ _ hg hl _ X _ hm hcrit L =>
  false_of_layer hg.2.2.2.1 (hg.2.2.2.2 X) hl (Nat.zero_lt_of_lt hm) L (hcrit L.Qv L.adm)

end

end QuaternionKernel.Layer2
