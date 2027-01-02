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

public import ThinPart.OrbitGeom.TQI

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G X Y : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction G Y]
  [Fintype Y]

/-- All coordinates are bounded by `B`. -/
def Bdd (B : ℕ) (x : X → ℤ) : Prop := ∀ i, |x i| ≤ B

theorem exists_bdd_map (φ : (X → ℤ) →+ (Y → ℤ)) :
    ∃ C : ℕ, ∀ B x, Bdd B x → Bdd (C * B) (φ x) := by
  refine ⟨∑ x, ∑ y, (φ (Pi.single x 1) y).natAbs, fun B z hz y => ?_⟩
  have e : φ z y = ∑ x, z x * φ (Pi.single x 1) y := by
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (Pi.single x (z x) : X → ℤ) = z x • Pi.single x 1 by rw [← Pi.single_smul]; simp,
      map_zsmul, Pi.smul_apply, smul_eq_mul]
  rw [e, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, mul_comm]
  gcongr
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun y => (φ (Pi.single x 1) y).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
  · exact hz x

/-- The index of the image of an injective endomorphism with bounded matrix. -/
theorem idx_le_of_bdd {S : AddSubgroup (X → ℤ)} (b : Basis Y ℤ S) (f : (X → ℤ) →+ (X → ℤ))
    (hf : ∀ x ∈ S, f x ∈ S) (hi : InjOn' S f) {B : ℕ}
    (hB : ∀ i j, |b.repr ⟨f (b i), hf _ (b i).2⟩ j| ≤ B) :
    (S.map f).relIndex S ≤ (Fintype.card Y).factorial * B ^ Fintype.card Y := by
  have hle : S.map f ≤ S := by rintro _ ⟨x, hx, rfl⟩; exact hf x hx
  have h := idx_tr hle b (b.map (mapE f S hi).toIntLinearEquiv)
  set A := tr hle b (b.map (mapE f S hi).toIntLinearEquiv)
  have hA : ∀ i j, |(A i j : ℝ)| ≤ B := fun i j => by exact_mod_cast hB i j
  have := Matrix.det_le (A := Matrix.of fun i j => (A i j : ℝ)) (abv := AbsoluteValue.abs) hA
  have : ((S.map f).relIndex S : ℝ) ≤ (Fintype.card Y).factorial * B ^ Fintype.card Y := by
    rw [h, adet, ← nsmul_eq_mul]; exact this
  exact_mod_cast this

/-- A short nonzero vector in a sublattice of finite index. -/
theorem exists_short {S L : AddSubgroup (X → ℤ)} (b : Basis Y ℤ S) [Nonempty Y]
    (h0 : L.relIndex S ≠ 0) :
    ∃ (t : ℕ) (c : Y → ℤ), t ^ Fintype.card Y ≤ 2 ^ Fintype.card Y * L.relIndex S ∧ Bdd t c ∧
      c ≠ 0 ∧ (b.equivFun.symm c : X → ℤ) ∈ L := by
  set a := L.relIndex S
  set r := Fintype.card Y
  have hr : r ≠ 0 := Fintype.card_ne_zero
  have hex : ∃ t : ℕ, a < t ^ r := ⟨a + 1, (Nat.lt_succ_self a).trans_le (Nat.le_self_pow hr _)⟩
  set t := Nat.find hex
  have ht : a < t ^ r := Nat.find_spec hex
  have ht0 : t ≠ 0 := fun h => by rw [h, zero_pow hr] at ht; omega
  have ht1 : (t - 1) ^ r ≤ a := not_lt.1 (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero ht0) one_pos))
  have ht2 : t ^ r ≤ 2 ^ r * a := by
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 ht0) with h | h
    · rw [← h, one_pow]; exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero h0)
    · exact (Nat.pow_le_pow_left (show t ≤ 2 * (t - 1) by omega) r).trans (by rw [mul_pow]; gcongr)
  let v : (Y → Fin t) → Y → ℤ := fun c i => c i
  have : (L.addSubgroupOf S).FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (S ⧸ L.addSubgroupOf S)
  obtain ⟨c, c', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c : Y → Fin t => (QuotientAddGroup.mk (b.equivFun.symm (v c)) : S ⧸ L.addSubgroupOf S))
    (by rw [← Nat.card_eq_fintype_card (α := S ⧸ _), Fintype.card_fun, Fintype.card_fin]; exact ht)
  refine ⟨t, v c - v c', ht2, fun i => ?_, fun h => hne (funext fun i => Fin.ext ?_), ?_⟩
  · have := (c i).2; have := (c' i).2
    simp only [v, Pi.sub_apply, abs_le]; omega
  · have := sub_eq_zero.1 (congrFun h i); simpa [v] using this
  · rw [map_sub, sub_eq_neg_add]
    exact (QuotientAddGroup.eq (s := L.addSubgroupOf S)).1 he.symm

/-- Left multiplication by `x`. -/
def lorb (x : G → ℤ) : (X → ℤ) →+ (X → ℤ) := AddMonoidHom.mk' (fun y => orb y x) fun y y' => orb_add y y' x

theorem exists_orb_ne {e : G → ℤ} {n : ℕ} (he : QI e n) (hs : Simp G (idl' e)) {y : G → ℤ}
    (hy : y ∈ idl' e) (hy0 : y ≠ 0) : ∃ g : G, orb (ga g y) e ≠ 0 := by
  by_contra hno
  push Not at hno
  let K : AddSubgroup (G → ℤ) :=
    idl' e ⊓ ⨅ g : G, ((lorb e).comp ((pact G G ℤ).op g)).ker
  have mK : ∀ z, z ∈ K ↔ z ∈ idl' e ∧ ∀ g : G, orb (ga g z) e = 0 := fun z => by
    simp only [K, mem_inf, mem_iInf]; rfl
  have hK : Stb G K := fun h z hz => (mK _).2 ⟨hs.1 h z ((mK z).1 hz).1, fun g => by
    rw [← ga_mul]; exact ((mK z).1 hz).2 _⟩
  have hi := hs.idx (S := K) inf_le_left hK ((mK y).2 ⟨hy, hno⟩) hy0
  have := ((mK _).1 (nsmul_mem_of_idx (T := K) e (mem_idl' e))).2 1
  rw [ga_one, orb_nsmul, he.2] at this
  exact he.ne hs.2.1 (eq_zero_of_nsmul' he.1 (eq_zero_of_nsmul' hi this))

/-- `ℤ[G] e` carries a short endomorphism into any sublattice of finite index. -/
theorem exists_jz {e : G → ℤ} {n : ℕ} (he : QI e n) (hs : Simp G (idl' e)) :
    ∃ K : ℕ, ∀ L ≤ idl' e, Stb G L → L.relIndex (idl' e) ≠ 0 →
      ∃ w ∈ L, InjOn' (idl' e) (orb w) ∧
        IdxLe ((idl' e).map (orb w)) (idl' e) (K * L.relIndex (idl' e)) := by
  set M := idl' e
  let b := bas M
  have : Nonempty (Fin (rk M)) := ⟨⟨0, rk_pos hs.2.1⟩⟩
  let syn : (Fin (rk M) → ℤ) →+ (G → ℤ) := M.subtype.comp b.equivFun.symm.toAddEquiv.toAddMonoidHom
  obtain ⟨N, R, hN, h1, h2⟩ := exists_qret M
  let ana : (G → ℤ) →+ (Fin (rk M) → ℤ) :=
    b.equivFun.toAddEquiv.toAddMonoidHom.comp (R.codRestrict M h1)
  let col : G → Fin (rk M) → (Fin (rk M) → ℤ) →+ (Fin (rk M) → ℤ) := fun g i =>
    ana.comp ((lorb (b i : G → ℤ)).comp (((pact G G ℤ).op g).comp syn))
  choose C hC using fun p : G × Fin (rk M) => exists_bdd_map (col p.1 p.2)
  set D := ∑ p, C p
  refine ⟨(rk M).factorial * D ^ rk M * 2 ^ rk M, fun L hle hL h0 => ?_⟩
  obtain ⟨t, c, ht, hc, hc0, hcL⟩ := exists_short b h0
  rw [Fintype.card_fin] at ht
  have hy0 : syn c ≠ 0 := fun h => hc0 (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h))
  obtain ⟨g, hg⟩ := exists_orb_ne he hs (hle hcL) hy0
  have hw : N • ga g (syn c) ∈ L := nsmul_mem (hL g _ hcL) _
  have hg' : orb (N • ga g (syn c)) e ≠ 0 := by
    rw [orb_nsmul]; exact fun h => hg (eq_zero_of_nsmul' hN h)
  set w := N • ga g (syn c)
  have hinj := hs.inj (lhom_orb w M) (mem_idl' e) hg'
  have hsub : M.map (orb w) ≤ L := by rintro _ ⟨x, -, rfl⟩; exact orb_mem hL hw x
  have hidx := hs.idx (hsub.trans hle) ((lhom_orb w M).stb_map hs.1)
    (mem_map_of_mem _ (mem_idl' e)) hg'
  have hbd := idx_le_of_bdd b (orb w) (fun x _ => hle (orb_mem hL hw x)) hinj (B := D * t)
    fun i j => by
      have : col g i c = b.repr ⟨orb w (b i), hle (orb_mem hL hw _)⟩ := by
        change ⇑(b.repr ⟨R _, h1 _⟩) = _
        congr 2
        exact Subtype.ext ((h2 _ (hle (orb_mem hL (hL g _ hcL) _))).trans (orb_nsmul _ _ _).symm)
      rw [← this]
      refine (hC (g, i) t c hc j).trans ?_
      gcongr
      exact Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (g, i))
  rw [Fintype.card_fin, mul_pow, ← mul_assoc] at hbd
  refine ⟨w, hw, hinj, hidx, hbd.trans ?_⟩
  rw [mul_assoc _ (2 ^ rk M)]
  exact Nat.mul_le_mul_left _ ht

end

end OrbitGeom.Tor
