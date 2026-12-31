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

public import Fried.Full.Cover.Tiling
public import Fried.Full.GeoContracts
public import Fried.Surface.Model

/-! The surface of the fibre with its deck shift and genus at least two. -/

@[expose] public section


namespace Fried.Full.Cover

open Fried.Surface

noncomputable section

/-- Genus at least two from two rows and two columns with a diagonal intersection pattern. -/
lemma genus_of_diag {A B Q : Type} {G : Fried.Gluing A B Q} (a a' : A) (b b' : B)
    (h00 : G.inter a b ≠ 0) (h10 : G.inter a' b = 0) (h01 : G.inter a b' = 0)
    (h11 : G.inter a' b' ≠ 0) : GenusAtLeastTwo (surface G) := by
  have e1 : ∀ a b, Growth.W ((vside G).dual b) ((hside G).core a) = G.inter a b :=
    fun a b => cross_hv.W_dual a b
  have e2 : ∀ a b, Growth.W ((hside G).dual a) ((vside G).core b) = G.inter a b := fun a b =>
    (cross_vh.W_dual b a).trans (congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)))
  set u : ℤ := (G.inter a b : ℤ) with hu
  set v : ℤ := (G.inter a' b' : ℤ) with hv
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  refine genus_of_W (S := surface G) ![(vside G).dual b, (vside G).dual b', (hside G).dual a,
    (hside G).dual a'] ![(hside G).core a, (hside G).core a', (vside G).core b, (vside G).core b']
    (Matrix.diagonal ![u, v, u, v]) (fun i j => ?_) ?_
  · fin_cases i <;> fin_cases j
    · exact e1 a b
    · exact (e1 a' b).trans (by rw [h10]; rfl)
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact (e1 a b').trans (by rw [h01]; rfl)
    · exact e1 a' b'
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact e2 a b
    · exact (e2 a b').trans (by rw [h01]; rfl)
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact (e2 a' b).trans (by rw [h10]; rfl)
    · exact e2 a' b'
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hu0, hv0]

variable {d : Datum} {m : ℕ} [NeZero (4 * m)]

lemma inter_ne (q : ZMod (4 * m)) : (glue d m).inter (false, q) (false, q) ≠ 0 := by
  have : Nonempty {t // (glue d m).row t = (false, q) ∧ (glue d m).col t = (false, q)} :=
    ⟨⟨tile0 false false 0 d.zero_mem q, by change (tile0 _ _ _ _ q).row = _; simp [row_tile0], rfl⟩⟩
  exact Nat.card_pos.ne'

omit [NeZero (4 * m)] in
/-- No shift equals `2m` modulo `4m`. -/
lemma cast_ne (hm : d.Below m) {l : ℤ} (hl : l ∈ d.D) :
    (l : ZMod (4 * m)) ≠ ((2 * m : ℤ) : ZMod (4 * m)) := by
  intro h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := abs_lt.1 (hm l hl)
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
  omega

lemma inter_eq (hm : d.Below m) (q r : ZMod (4 * m))
    (h : r - q = ((2 * m : ℤ) : ZMod (4 * m))) : (glue d m).inter (false, r) (false, q) = 0 := by
  have : IsEmpty {t // (glue d m).row t = (false, r) ∧ (glue d m).col t = (false, q)} := by
    refine ⟨fun ⟨⟨c, s⟩, h1, h2⟩ => cast_ne hm (mem c) ?_⟩
    change (c.i, s + (c.l : ZMod (4 * m))) = _ at h1
    change (c.j, s) = _ at h2
    rw [← h, ← (Prod.mk.inj h1).2, ← (Prod.mk.inj h2).2]; simp
  exact Nat.card_of_isEmpty

lemma genus (hm : d.Below m) : GenusAtLeastTwo (surface (glue d m)) := by
  set k : ZMod (4 * m) := ((2 * m : ℤ) : ZMod (4 * m))
  have hk : k + k = 0 := by
    have : ((4 * m : ℕ) : ZMod (4 * m)) = 0 := ZMod.natCast_self _
    rw [← this]; simp only [k]; push_cast; ring
  exact genus_of_diag (false, 0) (false, k) (false, 0) (false, k) (inter_ne 0)
    (inter_eq hm 0 k (sub_zero _)) (inter_eq hm k 0 (by rw [← hk]; ring)) (inter_ne k)

/-- The surface of the fibre. -/
def model (hm : d.Below m) : FibreModel d m where
  S := surface (glue d m)
  genus := genus hm
  G := glue d m
  row_eq _ := rfl
  col_eq _ := rfl
  R := realization _
  τ := permHomeo (aut d m)
  τ_cells t _ hp := permHomeo_pt (aut d m) t hp

theorem buildFibre : Fried.Full.Contract.BuildFibre := fun d m hm =>
  have : NeZero (4 * m) := ⟨by have := abs_lt.1 (hm 1 d.one_mem); omega⟩
  ⟨model hm⟩

end
end Fried.Full.Cover
