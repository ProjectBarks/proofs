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

public import QuaternionKernel.Trees.Ord

/-!
# The right ideal `L_ξ` attached to a point of `Tr`

`lat x` is a right `O`-ideal inside `O_S` with `L_{gξ} = g L_ξ`, whose elements have
integral norm.
-/

@[expose] public section

namespace QuaternionKernel.Trees

open NumberField IsDedekindDomain Finset
open QuaternionKernel.Algebra (gsmul)

noncomputable section

set_option linter.unusedSectionVars false

theorem nrd_le_one_of_inOS {k : Type} [Field k] [NumberField k] {a b : k}
    {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O)
    {W : Set (Place k)} {x : Quat a b} (hx : InOS O W x) {v : Place k} (hv : v ∉ W) :
    v.valuation k (nrd x) ≤ 1 := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨r, hr⟩ := ((Algebra.isOrder_iff.1 hO).gintegral h).1
  have h1 : v.valuation k (nrd (s • x)) ≤ 1 := hr ▸ v.valuation_le_one r
  rwa [gsmul, Algebra.nrd_smul, map_mul, map_pow, valuation_supp v hs hv, one_pow,
    one_mul] at h1

variable {Z : Setup} [Split Z]

/-- The right ideal `L_ξ`. -/
def lat (x : TZ Z) : Submodule (𝓞 Z.k) Z.D where
  carrier := (sys Z).lat x
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r y hy := by
    refine ⟨inOS_smul r hy.1, fun i => ?_⟩
    rw [gsmul, Sys.ρ_smul]
    exact (hy.2 i).smul (bd_emb_int i.1 r)

theorem mem_lat {x : TZ Z} {y : Z.D} :
    y ∈ lat x ↔ Z.InS y ∧ ∀ i, InLat (x i) (rho Z i y) := Iff.rfl

theorem lat_o : lat (o (FZ Z)) = Z.O :=
  Submodule.ext fun _ => Sys.mem_lat_o.trans (by rw [← ord_o]; rfl)

/-- `L_{gξ} = g L_ξ`. -/
theorem mul_mem_lat_act (g : Z.Gamma) {x : TZ Z} {y : Z.D} :
    g.1.val * y ∈ lat (act g.1 x) ↔ y ∈ lat x :=
  Sys.mul_mem_lat_mv (g := toU g.1) g.1.norm_eq g.2.1 g.2.2

/-- `L_ξ` is a right `O`-module. -/
theorem mul_mem_lat {x : TZ Z} {y z : Z.D} (hy : y ∈ lat x) (hz : z ∈ Z.O) : y * z ∈ lat x :=
  Sys.mul_mem_lat_right hy (O_le_ord_o hz)

/-- Elements of `L_ξ` have integral norm. -/
theorem isIntegral_nrd_of_mem_lat {x : TZ Z} {y : Z.D} (hy : y ∈ lat x) :
    IsIntegral ℤ (nrd y) := by
  obtain ⟨r, hr⟩ : ∃ r : 𝓞 Z.k, (r : Z.k) = nrd y :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one Z.k _ fun v => by
      by_cases hv : v ∈ Z.S
      · rw [valuation_le_one_iff, ← ordF_eq Z ⟨v, hv⟩]
        exact Sys.ordF_nrd_nonneg (S := sys Z) hy ⟨v, hv⟩
      · exact nrd_le_one_of_inOS Z.isOrder hy.1 hv
  exact hr ▸ r.2

/-- Dividing by an integer prime to `S` preserves `L_ξ` inside `O_S`. -/
theorem mem_lat_of_smul {x : TZ Z} {y : Z.D} (hy : Z.InS y) {b : 𝓞 Z.k} (hb : b ≠ 0)
    (hbS : ∀ v ∈ Z.S, b ∉ v.asIdeal) (h : b • y ∈ lat x) : y ∈ lat x := by
  refine ⟨hy, fun i => ?_⟩
  have h1 := h.2 i
  have he : ex (algebraMap Z.k (FZ Z i) b) = 0 := by
    rw [ex_alg, ordF_eq, (ordv_eq_zero_iff _ hb).2 (hbS i.1 i.2), neg_zero]
  rw [gsmul, Sys.ρ_smul, InLat, Matrix.mul_smul, ← he, ← add_zero (ex _)] at h1
  exact (mbd_smul (alg_ne (F := FZ Z) i (coe_ne hb))).1 h1

/-- In the parity class of `o`, `L_ξ` contains an element moving `o` to `ξ` whose norm is a
unit at every place of `S`. -/
theorem exists_gen_lat {x : TZ Z} (hx : Same (o (FZ Z)) x) :
    ∃ e : Z.Dˣ, (e : Z.D) ∈ lat x ∧ actU e (o (FZ Z)) = x ∧
      ∀ i : Z.S, ordv i.1 (nrd (e : Z.D)) = 0 := by
  choose g hg hgx using fun i => exists_det_one_smul (hx i)
  obtain ⟨e, he, hc⟩ := (dense Z).exists_close g
  have hv : ∀ i, vert ((sys Z).act e i) = x i := fun i => by
    rw [(hc i).1, ← smul_root]; exact hgx i
  have hd : ∀ i, dex ((sys Z).act e i) = 0 := fun i => (hc i).2.trans (dex_of_det_one (hg i))
  refine ⟨e, ⟨he, fun i => ?_⟩, funext fun i => ?_, fun i => ?_⟩
  · rw [← hv i, inLat_iff (Or.inl (hd i)), ← Sys.mat_act, mat_inv_mul]; exact mbd_one
  · change (sys Z).act e i • root _ = _; rw [smul_root, hv]
  · have := hd i; rw [Sys.dex_act, ordF_eq, sys_nrd] at this; omega

/-- If `g r ∈ L_ξ` then `g o` is close to `ξ`, with a bound depending only on `r`. -/
theorem exists_dst_le_of_mem_lat {r : Z.D} (hr : r ≠ 0) : ∃ C : ℕ,
    ∀ (g : Z.G) (x : TZ Z), g.val * r ∈ lat x → ∀ i, dst (act g (o (FZ Z)) i) (x i) ≤ C := by
  let u : Z.Dˣ := Algebra.mkUnit r fun h => hr (Z.aniso r h)
  let c : Z.S → ℕ := fun i =>
    (ordF (FZ Z) i (nrd r)).toNat + dst (root (Kv i.1)) (actU u (o (FZ Z)) i)
  refine ⟨∑ i, c i, fun g x h i => le_trans ?_ (single_le_sum (f := c)
    (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
  have := Sys.dst_le_of_mul_mem_lat (S := sys Z) (g := toU g) g.norm_eq u h i
  change (dst (act g (o (FZ Z)) i) (x i) : ℤ) ≤
    ordF (FZ Z) i (nrd r) + dst (root (Kv i.1)) (actU u (o (FZ Z)) i) at this
  simp only [c]; omega

end

end QuaternionKernel.Trees
