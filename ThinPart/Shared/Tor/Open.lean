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

public import ThinPart.Shared.Tor.RealC

@[expose] public section

set_option linter.all false

/-!
# Openness of closures at good primes

Let `H` be a group of automorphisms over `L` containing a nontrivial element `b` over `k`
congruent to `1` modulo `w²`, whose powers are conjugated into `H` by finitely many automorphisms over `k` whose
`ℤ`-span has finite index in the integral matrices. At a good split prime `w` every
automorphism sufficiently close to `1` is approximated to any depth by elements of `H`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith Shared.Torus NumberField
open LevelTheory.Ad (proj_ad proj_apply dual defect sub_ad_proj)

noncomputable section

variable {D : ℕ} {L : Type} [Field L] [NumberField L]

/-! ### Approximation -/

/-- `M` is approximated to any depth at `w` by elements of `H`. -/
abbrev Apx (w : Pm L) (H : Subgroup (Mat D L)ˣ) (M : (Mat D L)ˣ) : Prop :=
  ∀ K : ℕ, ∃ h ∈ H, Dm w K ((h : Mat D L) - (M : Mat D L))

section Apx
variable {w : Pm L} {H : Subgroup (Mat D L)ˣ} {M N : (Mat D L)ˣ} {i j l : ℤ}

/-- A depth valid for two matrices. -/
theorem exists_dm₂ (w : Pm L) (A B : Mat D L) : ∃ l : ℤ, l ≤ 0 ∧ Dm w l A ∧ Dm w l B := by
  obtain ⟨a, ha⟩ := exists_dm w A
  obtain ⟨b, hb⟩ := exists_dm w B
  exact ⟨min 0 (min a b), by omega, ha.mono (by omega), hb.mono (by omega)⟩

theorem Apx.int (h : Apx w H M) (K : ℤ) : ∃ g ∈ H, Dm w K ((g : Mat D L) - (M : Mat D L)) :=
  let ⟨g, hg, e⟩ := h K.toNat; ⟨g, hg, e.mono (Int.self_le_toNat K)⟩

theorem dm_mul_sub {A A' B B' : Mat D L} (hA : Dm w l A) (hB : Dm w l B)
    (h : Dm w (i - 2 * l) (A' - A)) (h' : Dm w (i - 2 * l) (B' - B)) (hl : l ≤ 0)
    (hi : l ≤ i - 2 * l) : Dm w i (A' * B' - A * B) := by
  have hA' : Dm w l A' := by simpa using (h.mono hi).add hA
  have := (hA'.mul' h' (l := i) (by omega)).add (h.mul' hB (l := i) (by omega))
  convert this using 1; noncomm_ring

theorem Apx.mul (h : Apx w H M) (h' : Apx w H N) : Apx w H (M * N) := fun K => by
  obtain ⟨l, hl, hM, hN⟩ := exists_dm₂ w (M : Mat D L) N
  obtain ⟨g, hg, e⟩ := h.int (K - 2 * l)
  obtain ⟨g', hg', e'⟩ := h'.int (K - 2 * l)
  exact ⟨g * g', mul_mem hg hg', dm_mul_sub hM hN e e' hl (by omega)⟩

theorem Apx.inv (h : Apx w H M) : Apx w H M⁻¹ := fun K => by
  obtain ⟨l, hl, hB, -⟩ := exists_dm₂ w ((M⁻¹ : (Mat D L)ˣ) : Mat D L) 0
  obtain ⟨g, hg, e⟩ := h.int (K + 1 - 2 * l)
  have hc : Cg w (K + 1 - l) (M⁻¹ * g) := by
    have := hB.mul' e (l := K + 1 - l) (by omega)
    rwa [mul_sub, Units.inv_mul] at this
  have := (Dm.mul' (hc.inv (by omega)) hB (l := K) (by omega))
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  rwa [sub_mul, one_mul, ← Units.val_mul, show (M⁻¹ * g)⁻¹ * M⁻¹ = g⁻¹ by group] at this

/-- The closure of `H` at `w`. -/
abbrev clo (w : Pm L) (H : Subgroup (Mat D L)ˣ) : Subgroup (Mat D L)ˣ where
  carrier := {M | Apx w H M}
  one_mem' _ := ⟨1, one_mem _, by rw [sub_self]; exact dm_zero⟩
  mul_mem' := Apx.mul
  inv_mem' := Apx.inv

theorem mem_clo : M ∈ clo w H ↔ Apx w H M := Iff.rfl

theorem clo_mono {H' : Subgroup (Mat D L)ˣ} (h : H ≤ H') : clo w H ≤ clo w H' := fun _ hM K =>
  let ⟨g, hg, e⟩ := hM K; ⟨g, h hg, e⟩

theorem conj_mem_clo {s : (Mat D L)ˣ} (hs : ∀ h ∈ H, s * h * s⁻¹ ∈ H) (h : M ∈ clo w H) :
    s * M * s⁻¹ ∈ clo w H := fun K => by
  obtain ⟨l, hl, h1, h2⟩ := exists_dm₂ w (s : Mat D L) ((s⁻¹ : (Mat D L)ˣ) : Mat D L)
  obtain ⟨g, hg, e⟩ := Apx.int h (K - 2 * l)
  refine ⟨_, hs g hg, ?_⟩
  have := (h1.mul e).mul' h2 (l := K) (by omega)
  rwa [mul_sub, sub_mul] at this

theorem dm_cju {s : (Mat D L)ˣ} (hs : Ig w s) {A : Mat D L} (h : Dm w i A) : Dm w i (cju s A) :=
  (hs.1.mul h).mul' hs.2 (by omega)

end Apx

/-! ### Good primes for a bracket -/

/-- The structure constants and the dual basis are integral at `w`. -/
structure GoodC (w : Pm L) (c : Bracket D L) : Prop where
  bas : ∀ i, Dm w 0 (ad c (Pi.single i 1))
  du : ∀ i, Dm w 0 (ad c (dual c i))

theorem ev_goodC (c : Bracket D L) : Ev L fun w => GoodC w c :=
  ((Ev.all fun i => ev_dm (ad c (Pi.single i 1))).and
    (Ev.all fun i => ev_dm (ad c (dual c i)))).mono fun _ h => ⟨h.1, h.2⟩

theorem dv_single {w : Pm L} (i : Fin D) : Dv w 0 (Pi.single i 1 : Vec D L) := fun j => by
  rw [Pi.single_apply]; split_ifs
  exacts [dp_one w, dp_zero w 0]

theorem dm_of_mulVec {w : Pm L} {i : ℤ} {A : Mat D L}
    (h : ∀ j, Dv w i (A *ᵥ Pi.single j 1)) : Dm w i A := fun a b => by
  simpa using h b a

theorem ad_neg' (c : Bracket D L) (x : Vec D L) : ad c (-x) = -ad c x := map_neg (adL c) x

theorem ad_sub' (c : Bracket D L) (x y : Vec D L) : ad c (x - y) = ad c x - ad c y :=
  map_sub (adL c) x y

theorem ad_nsmul' (c : Bracket D L) (n : ℕ) (x : Vec D L) : ad c (n • x) = n • ad c x :=
  map_nsmul (adL c) n x

namespace GoodC
variable {w : Pm L} {c : Bracket D L} (G : GoodC w c) {i j : ℤ}
include G

theorem adm {x : Vec D L} (hx : Dv w i x) : Dm w i (ad c x) := by
  rw [← LevelTheory.Ad.expand x, ← adL_apply, map_sum]
  exact dm_sum _ fun a _ => by
    rw [map_smul]; exact Dm.smul' (hx a) (G.bas a) (by omega)

theorem prj {A : Mat D L} (hA : Dm w i A) : Dv w i (lproj c A) := fun a =>
  (hA.mul' (G.du a) (by omega)).trace

theorem dfc {g : Mat D L} (hg : PreservesBracket c g) (h : Dm w i (g - 1))
    (hc : IsSemisimple c) : Dm w (i + i) (g - 1 - ad c (lproj c (g - 1))) :=
  dm_of_mulVec fun b => by
    rw [sub_ad_proj hc]
    have e : defect c (g - 1) (Pi.single b 1) = ad c ((g - 1) *ᵥ Pi.single b 1) * (g - 1) := by
      rw [defect, sub_mulVec, one_mulVec, ad_sub', sub_mul, one_mul, mul_ad_of_preserves hg]; noncomm_ring
    rw [e]
    rw [show (∑ j, (ad c ((g - 1) *ᵥ Pi.single b 1) * (g - 1) * ad c (dual c j)).trace •
        (LevelTheory.Ad.bas j : Vec D L)) =
        lproj c (ad c ((g - 1) *ᵥ Pi.single b 1) * (g - 1)) from LevelTheory.Ad.expand _]
    exact (G.prj ((G.adm (h.mulVec' (dv_single b) (l := i) (by omega))).mul h)).neg

end GoodC

/-! ### Layers -/

section Layer
variable {w : Pm L} {c : Bracket D L} {H : Subgroup (Mat D L)ˣ} {i : ℤ}

theorem mul_sub_one {A B : Mat D L} (hA : Dm w i (A - 1)) (hB : Dm w i (B - 1)) :
    Dm w (i + i) (A * B - 1 - ((A - 1) + (B - 1))) := by
  convert hA.mul hB using 1; noncomm_ring

theorem pow_sub_one {A : Mat D L} (hA : Dm w i (A - 1)) (hi : 0 ≤ i) (n : ℕ) :
    Dm w (i + i) (A ^ n - 1 - n • (A - 1)) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, sub_self, sub_self]; exact dm_zero
  | succ n ih =>
    have h1 : Dm w i (A ^ n - 1) := by simpa using (ih.mono (by omega)).add (hA.nsmul n)
    have := (mul_sub_one h1 hA).add ih
    convert this using 1; rw [pow_succ, succ_nsmul]; abel

/-- `X` is the leading term at depth `i` of an element of `H`. -/
def Lay (w : Pm L) (c : Bracket D L) (H : Subgroup (Mat D L)ˣ) (i : ℤ) (X : Vec D L) : Prop :=
  Dv w i X ∧ ∃ h ∈ H, Dm w (i + 1) ((h : Mat D L) - 1 - ad c X)

namespace Lay
variable {X Y : Vec D L} (G : GoodC w c) (hi : 1 ≤ i)

theorem cg {h : (Mat D L)ˣ} (G : GoodC w c) (hX : Dv w i X)
    (e : Dm w (i + 1) ((h : Mat D L) - 1 - ad c X)) : Cg w i h := by
  unfold Cg; simpa using (e.mono (by omega)).add (G.adm hX)

theorem zero : Lay w c H i 0 :=
  ⟨dv_zero, 1, one_mem _, by rw [Units.val_one, sub_self, ad_zero, sub_self]; exact dm_zero⟩

include G hi

theorem add (h : Lay w c H i X) (h' : Lay w c H i Y) : Lay w c H i (X + Y) := by
  obtain ⟨hX, g, hg, e⟩ := h
  obtain ⟨hY, g', hg', e'⟩ := h'
  refine ⟨hX.add hY, g * g', mul_mem hg hg', ?_⟩
  have := (((mul_sub_one (cg G hX e) (cg G hY e')).mono (j := i + 1) (by omega)).add e).add e'
  convert this using 1; rw [ad_add, Units.val_mul]; abel

theorem neg (h : Lay w c H i X) : Lay w c H i (-X) := by
  obtain ⟨hX, g, hg, e⟩ := h
  refine ⟨hX.neg, g⁻¹, inv_mem hg, ?_⟩
  have h1 := cg G hX e
  have := ((mul_sub_one h1 (h1.inv hi)).mono (j := i + 1) (by omega)).add e
  rw [Units.mul_inv] at this
  convert this.neg using 1; rw [ad_neg']; abel

theorem congr (h : Lay w c H i X) (e : Dv w (i + 1) (Y - X)) : Lay w c H i Y := by
  obtain ⟨hX, g, hg, e'⟩ := h
  refine ⟨by simpa using (e.mono (by omega)).add hX, g, hg, ?_⟩
  have := e'.sub (G.adm e)
  rwa [ad_sub', sub_sub_sub_cancel_right] at this

theorem conj {H' : Subgroup (Mat D L)ˣ} {s : (Mat D L)ˣ} (hs : s ∈ autGroup c) (hs' : Ig w s)
    (hn : ∀ h ∈ H', s * h * s⁻¹ ∈ H) (h : Lay w c H' i X) : Lay w c H i ((s : Mat D L) *ᵥ X) := by
  obtain ⟨hX, g, hg, e⟩ := h
  refine ⟨hs'.1.mulVec' hX (by omega), _, hn g hg, ?_⟩
  have := dm_cju hs' e
  rwa [show ∀ A B : Mat D L, cju s (A - B) = cju s A - cju s B from fun A B => map_sub (cjuHom s) A B,
    show cju s ((g : Mat D L) - 1) = cju s g - cju s 1 from map_sub (cjuHom s) _ _, cju_one,
    ← ad_mulVec_cju hs] at this

end Lay

end Layer

/-! ### Successive approximation -/

/-- Full layers from depth `m` on give openness. -/
theorem mem_clo_of_lay {w : Pm L} {c : Bracket D L} {H : Subgroup (Mat D L)ˣ}
    (G : GoodC w c) (hc : IsSemisimple c) (hH : H ≤ autGroup c) {m : ℕ} (hm : 1 ≤ m)
    (hl : ∀ n : ℕ, ∀ Y : Vec D L, Dv w (m + n) Y → Lay w c H (m + n) Y)
    {g : (Mat D L)ˣ} (hg : g ∈ autGroup c) (hgm : Cg w m g) : g ∈ clo w H := by
  have key : ∀ n : ℕ, ∃ h ∈ H, Cg w (m + n) (h⁻¹ * g) := fun n => by
    induction n with
    | zero => exact ⟨1, one_mem _, by simpa using hgm⟩
    | succ n ih =>
      obtain ⟨h, hh, e⟩ := ih
      set u := h⁻¹ * g
      have hu : u ∈ autGroup c := mul_mem (inv_mem (hH hh)) hg
      obtain ⟨hX, h', hh', e'⟩ := hl n _ (G.prj e)
      refine ⟨h * h', mul_mem hh hh', ?_⟩
      rw [show (h * h')⁻¹ * g = h'⁻¹ * u by simp [u, mul_assoc]]
      have h3 := (G.dfc hu e hc).mono (j := m + n + 1) (by omega)
      have h4 := ((Lay.cg G hX e').ig (by omega)).2.mul' (h3.sub e') (l := m + n + 1) (by omega)
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, mul_sub, Units.inv_mul] at h4
      exact Cg.mono h4 (by push_cast; omega)
  rw [mem_clo]; intro K
  obtain ⟨h, hh, e⟩ := key K
  refine ⟨h, hh, ?_⟩
  have hg0 : Dm w 0 (g : Mat D L) := hgm.dm (by omega)
  have := hg0.mul' (e.inv (by omega)) (l := K) (by omega)
  rwa [mul_sub, mul_one, ← Units.val_mul, show g * (h⁻¹ * g)⁻¹ = h by group] at this

/-! ### Openness -/

section Open
variable {k : Type} [Field k] [NumberField k] [Algebra k L] [IsGalois k L] {c : Bracket D k}

variable (L) in
/-- Base change of vectors. -/
def upv : Vec D k →+ Vec D L := (algebraMap k L).toAddMonoidHom.compLeft (Fin D)

theorem upv_apply (x : Vec D k) : upv L x = algebraMap k L ∘ x := rfl

theorem map_sub_one (A : Mat D k) : (A - 1).map (algebraMap k L) = A.map (algebraMap k L) - 1 := by
  rw [Matrix.map_sub _ (map_sub _)]; simp

/-- The vectors over `k` in a layer. -/
def layK {w : Pm L} {c' : Bracket D L} (G : GoodC w c') (H : Subgroup (Mat D L)ˣ) {i : ℤ}
    (hi : 1 ≤ i) : AddSubgroup (Vec D k) where
  carrier := {z | Lay w c' H i (upv L z)}
  zero_mem' := by rw [Set.mem_setOf_eq, map_zero]; exact Lay.zero
  add_mem' h h' := by rw [Set.mem_setOf_eq, map_add]; exact Lay.add G hi h h'
  neg_mem' h := by rw [Set.mem_setOf_eq, map_neg]; exact Lay.neg G hi h

/-- The hypotheses of openness. The elements of `F` conjugate `H'` into `H`. -/
structure Opn (w : Pm L) (c : Bracket D k) (H H' : Subgroup (Mat D L)ˣ)
    (F : Finset (Mat D k)ˣ) (M : ℕ) : Prop where
  good : GoodC w (c.map (algebraMap k L))
  ss : IsSemisimple c
  split : Split k w
  unram : ord w (rc w : L) = 1
  unit : ord w (M : L) = 0
  pos : 0 < M
  le : H ≤ autGroup (c.map (algebraMap k L))
  aut : ∀ g ∈ F, g ∈ autGroup c ∧ Ig w (bc (algebraMap k L) g) ∧
    ∀ h ∈ H', bc (algebraMap k L) g * h * (bc (algebraMap k L) g)⁻¹ ∈ H
  span : ∀ (i : ℤ) (Λ : AddSubgroup (Vec D k)) (x : Vec D k),
    (∀ y, Dv w (i + 1) (upv L y) → y ∈ Λ) →
    (∀ g ∈ F, (g : Mat D k) *ᵥ x ∈ Λ ∧ Dv w i (upv L ((g : Mat D k) *ᵥ x))) →
    ∀ A ∈ intMat k D, M • (A *ᵥ x) ∈ Λ

namespace Opn
variable {w : Pm L} {H H' : Subgroup (Mat D L)ˣ} {F : Finset (Mat D k)ˣ} {M : ℕ}
  (O : Opn w c H H' F M) {i : ℤ}
include O

/-- A layer containing a vector over `k` of exact depth `i` is full. -/
theorem fill (hi : 1 ≤ i) {x : Vec D k} {a : Fin D} (ha : algebraMap k L (x a) ≠ 0)
    (hxa : ord w (algebraMap k L (x a)) = i)
    (hx : Lay w (c.map (algebraMap k L)) H' i (upv L x)) {Y : Vec D L} (hY : Dv w i Y) :
    Lay w (c.map (algebraMap k L)) H i Y := by
  classical
  set t := algebraMap k L (x a) with ht
  have hM : (M : L) ≠ 0 := Nat.cast_ne_zero.2 O.pos.ne'
  have hMt : (M : L) * t ≠ 0 := mul_ne_zero hM ha
  have ho : ord w ((M : L) * t) = i := by rw [ord_mul hM ha, O.unit, hxa, zero_add]
  have h1 : ∀ b, ∃ θ : 𝓞 k, Dp w 1 (((M : L) * t)⁻¹ * Y b - algebraMap k L θ) := fun b =>
    exists_res_split O.split ((dp_mul_iff (inv_ne_zero hMt)).2 (by
      rw [ord_inv hMt, ho, zero_sub, neg_neg]; exact hY b))
  choose θ hθ using h1
  let A : Mat D k := Matrix.of fun b d => if d = a then (θ b : k) else 0
  have hA : A ∈ intMat k D := mem_intMat.2 fun b d => by
    simp only [A, of_apply]; split_ifs
    exacts [(θ b).isIntegral_coe, isIntegral_zero]
  have hAx : ∀ b, (A *ᵥ x) b = θ b * x a := fun b => by simp [A, mulVec, dotProduct]
  have h2 : Lay w (c.map (algebraMap k L)) H i (upv L (M • (A *ᵥ x))) :=
    O.span i (layK O.good H hi) x (fun y hy => Lay.congr O.good hi Lay.zero (by rwa [sub_zero]))
    (fun g hg => by
    obtain ⟨g1, g2, g3⟩ := O.aut g hg
    have := Lay.conj O.good hi (s := bc (algebraMap k L) g) (preserves_map _ g1) g2 g3 hx
    rw [coe_bc, upv_apply, map_mulVec'] at this
    exact ⟨this, this.1⟩) A hA
  refine Lay.congr O.good hi h2 fun b => ?_
  have := (dp_self w ((M : L) * t)).mul' (hθ b) (l := i + 1) (by omega)
  rw [mul_sub, mul_inv_cancel_left₀ hMt] at this
  have e : upv L (M • (A *ᵥ x)) b = (M : L) * t * algebraMap k L (θ b) := by
    rw [upv_apply, Function.comp_apply, Pi.smul_apply, hAx, nsmul_eq_mul, map_mul, map_mul,
      map_natCast, ht]; ring
  rwa [Pi.sub_apply, e]

/-- An element over `k` of exact depth `i ≥ 2` fills the layer. -/
theorem fill_of {b : (Mat D k)ˣ} (hb : b ∈ autGroup c) (hH : bc (algebraMap k L) b ∈ H')
    (hi : 2 ≤ i) (hm : Cg w i (bc (algebraMap k L) b)) (hm' : ¬ Cg w (i + 1) (bc (algebraMap k L) b))
    {Y : Vec D L} (hY : Dv w i Y) : Lay w (c.map (algebraMap k L)) H i Y := by
  have hd := (O.good.dfc (preserves_map (algebraMap k L) hb) hm
    (isSemisimple_map _ O.ss)).mono (j := i + 1) (by omega)
  set x := lproj c ((b : Mat D k) - 1)
  have hx : upv L x = lproj (c.map (algebraMap k L)) ((b : Mat D k).map (algebraMap k L) - 1) := by
    rw [upv_apply, ← lproj_map O.ss, map_sub_one]
  have hxv : Dv w i (upv L x) := hx ▸ O.good.prj hm
  have hnx : ¬ Dv w (i + 1) (upv L x) := fun h => hm' (by
    rw [hx] at h
    have := hd.add (O.good.adm h)
    rwa [sub_add_cancel] at this)
  obtain ⟨a, ha⟩ := not_forall.1 hnx
  change ¬ Dp w _ (algebraMap k L (x a)) at ha
  have ha0 : algebraMap k L (x a) ≠ 0 := fun e => ha (e ▸ dp_zero w _)
  have hxa : ord w (algebraMap k L (x a)) = i := by
    have : i ≤ ord w (algebraMap k L (x a)) := (dp_iff ha0).1 (hxv a)
    rw [dp_iff ha0] at ha; omega
  exact O.fill (by omega) ha0 hxa ⟨hxv, _, hH, by rw [hx]; exact hd⟩ hY

theorem step {b : (Mat D k)ˣ} (hi : 2 ≤ i) (hm : Cg w i (bc (algebraMap k L) b))
    (hm' : ¬ Cg w (i + 1) (bc (algebraMap k L) b)) :
    Cg w (i + 1) (bc (algebraMap k L) (b ^ rc w)) ∧
      ¬ Cg w (i + 1 + 1) (bc (algebraMap k L) (b ^ rc w)) := by
  rw [map_pow]
  unfold Cg at *
  rw [Units.val_pow_eq_pow_val]
  have e := pow_sub_one hm (by omega) (rc w)
  rw [← Nat.cast_smul_eq_nsmul L] at e
  refine ⟨?_, fun h => hm' ?_⟩
  · have := (e.mono (j := i + 1) (by omega)).add
      (Dm.smul' (dp_self w (rc w : L)) hm (l := i + 1) (by rw [O.unram]; omega))
    rwa [sub_add_cancel] at this
  · have := h.sub (e.mono (by omega))
    rw [sub_sub_cancel, dm_smul_iff (rc_ne w), O.unram, add_sub_cancel_right] at this
    exact this

/-- **Openness.** -/
theorem exists_open {b : (Mat D k)ˣ} (hb : b ∈ autGroup c) (hb1 : b ≠ 1)
    (hH : bc (algebraMap k L) b ∈ H') (h2 : Cg w 2 (bc (algebraMap k L) b)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ g ∈ autGroup (c.map (algebraMap k L)), Cg w m g → g ∈ clo w H := by
  have hne : (bc (algebraMap k L) b : Mat D L) - 1 ≠ 0 := fun e => hb1 (bc_inj (algebraMap k L)
    (Units.ext (by rw [map_one]; exact sub_eq_zero.1 e)))
  obtain ⟨p, q, hpq, hm⟩ := exists_exact_m w hne
  set m := ord w (((bc (algebraMap k L) b : Mat D L) - 1) p q) with hmdef
  have hm2 : 2 ≤ m := (dp_iff hpq).1 (h2 p q)
  have hm' : ¬ Cg w (m + 1) (bc (algebraMap k L) b) := fun h => by
    have := (dp_iff hpq).1 (h p q); omega
  have key : ∀ n : ℕ, ∃ b' ∈ autGroup c, bc (algebraMap k L) b' ∈ H' ∧
      Cg w (m + n) (bc (algebraMap k L) b') ∧ ¬ Cg w (m + n + 1) (bc (algebraMap k L) b') := by
    intro n
    induction n with
    | zero => exact ⟨b, hb, hH, by rw [Nat.cast_zero, add_zero]; exact hm, by rw [Nat.cast_zero, add_zero]; exact hm'⟩
    | succ n ih =>
      obtain ⟨b', h1, h3, h4, h5⟩ := ih
      refine ⟨b' ^ rc w, pow_mem h1 _, by rw [map_pow]; exact pow_mem h3 _, ?_⟩
      rw [Nat.cast_succ, ← add_assoc]; exact O.step (by omega) h4 h5
  refine ⟨m.toNat, by omega, fun g hg hgm => mem_clo_of_lay O.good (isSemisimple_map _ O.ss) O.le
    (by omega) (fun n Y hY => ?_) hg hgm⟩
  rw [Int.toNat_of_nonneg (by omega)] at hY ⊢
  obtain ⟨b', h1, h3, h4, h5⟩ := key n
  exact O.fill_of h1 h3 (by omega) h4 h5 hY

end Opn

end Open

end

end Shared.Tor
