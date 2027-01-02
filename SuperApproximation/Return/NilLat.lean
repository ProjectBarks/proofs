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

public import SuperApproximation.Return.Build

/-!
# Lattices and layer coordinates for the concrete nilpotent tower

`InM L m x` says that `x ∈ m L`. Fixed linear maps and fixed polynomials in a matrix map
`m L` into `m L'` up to a fixed denominator. `LayC W W'` are coordinates on `W ⧸ W'`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset
open Shared (QMat QVec DvdS DvdV redV moduli)
open Expansion (sint sintMod)
open SuperApproximation (ratMod)

noncomputable section

/-! ### Multiples of a lattice -/

/-- `x ∈ m L`. -/
def InM {V : Type*} [AddCommGroup V] (L : AddSubgroup V) (m : ℕ) (x : V) : Prop :=
  ∃ y ∈ L, x = m • y

namespace InM
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {L : AddSubgroup V} {m n : ℕ} {x y : V}

theorem one_iff : InM L 1 x ↔ x ∈ L := ⟨fun ⟨y, hy, e⟩ => by rwa [e, one_smul], fun h => ⟨x, h, (one_smul _ _).symm⟩⟩
theorem zero : InM L m 0 := ⟨0, L.zero_mem, (smul_zero _).symm⟩
theorem mem (h : InM L m x) : x ∈ L := by obtain ⟨y, hy, rfl⟩ := h; exact L.nsmul_mem hy m
theorem add (hx : InM L m x) (hy : InM L m y) : InM L m (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨_, L.add_mem ha hb, (smul_add _ _ _).symm⟩
theorem neg (hx : InM L m x) : InM L m (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx; exact ⟨_, L.neg_mem ha, (smul_neg _ _).symm⟩
theorem sub (hx : InM L m x) (hy : InM L m y) : InM L m (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem nsmul (hx : InM L m x) (k : ℕ) : InM L m (k • x) := by
  obtain ⟨a, ha, rfl⟩ := hx; exact ⟨_, L.nsmul_mem ha k, smul_comm _ _ _⟩
theorem zsmul (hx : InM L m x) (k : ℤ) : InM L m (k • x) := by
  obtain ⟨a, ha, rfl⟩ := hx; exact ⟨_, L.zsmul_mem ha k, smul_comm _ _ _⟩
theorem sum {ι : Type*} {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, InM L m (f i)) :
    InM L m (∑ i ∈ s, f i) := sum_induction f _ (fun _ _ => add) zero h
theorem of_dvd (hd : n ∣ m) (hx : InM L m x) : InM L n x := by
  obtain ⟨k, rfl⟩ := hd; obtain ⟨a, ha, rfl⟩ := hx; exact ⟨_, L.nsmul_mem ha k, mul_smul _ _ _⟩
theorem mul_left (k : ℕ) (hx : InM L m x) : InM L (k * m) (k • x) := by
  obtain ⟨a, ha, rfl⟩ := hx; exact ⟨a, ha, (mul_smul _ _ _).symm⟩
theorem map {L' : AddSubgroup W} (f : V →+ W) (hf : ∀ y ∈ L, f y ∈ L') (hx : InM L m x) :
    InM L' m (f x) := by
  obtain ⟨a, ha, rfl⟩ := hx; exact ⟨_, hf a ha, map_nsmul f m a⟩

end InM

/-- `f` maps `m L` into `m L'` up to the factor `c`. -/
def Bnd {V W : Type*} [AddCommGroup V] [AddCommGroup W] (L : AddSubgroup V) (L' : AddSubgroup W)
    (c : ℕ) (f : V → W) : Prop := ∀ m, ∀ x, InM L m x → InM L' m (c • f x)

theorem Bnd.mul {V W : Type*} [AddCommGroup V] [AddCommGroup W] {L : AddSubgroup V}
    {L' : AddSubgroup W} {c : ℕ} {f : V → W} (h : Bnd L L' c f) (k : ℕ) : Bnd L L' (k * c) f :=
  fun m x hx => by rw [mul_smul]; exact (h m x hx).nsmul k

theorem Bnd.of_dvd {V W : Type*} [AddCommGroup V] [AddCommGroup W] {L : AddSubgroup V}
    {L' : AddSubgroup W} {c c' : ℕ} {f : V → W} (h : Bnd L L' c f) (hd : c ∣ c') : Bnd L L' c' f := by
  obtain ⟨k, rfl⟩ := hd; rw [mul_comm]; exact h.mul k

theorem Bnd.comp {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module ℚ W] [Module ℚ U] {L : AddSubgroup V} {L' : AddSubgroup W} {L'' : AddSubgroup U} {c c' : ℕ}
    {f : V → W} (g : W →ₗ[ℚ] U) (h : Bnd L L' c f) (h' : Bnd L' L'' c' g) :
    Bnd L L'' (c * c') fun x => g (f x) := fun m x hx => by
  have := h' m _ (h m x hx)
  rwa [map_nsmul, smul_comm, ← mul_smul] at this

/-! ### Standard lattices -/

variable {q₀ d n : ℕ}

/-- Matrices over `ℤ[1/q₀]`. -/
def mL (q₀ d : ℕ) : AddSubgroup (QMat d) where
  carrier := {x | ∀ i j, x i j ∈ sint q₀}
  add_mem' hx hy i j := add_mem (hx i j) (hy i j)
  zero_mem' _ _ := zero_mem _
  neg_mem' hx i j := neg_mem (hx i j)

/-- Vectors over `ℤ[1/q₀]`. -/
def vL (q₀ n : ℕ) : AddSubgroup (QVec n) where
  carrier := {x | ∀ i, x i ∈ sint q₀}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  neg_mem' hx i := neg_mem (hx i)

theorem inM_vL {m : ℕ} {x : QVec n} : InM (vL q₀ n) m x ↔ DvdV q₀ m x := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i; exact ⟨y i, hy i, by simp⟩
  · intro h; choose y hy e using h; exact ⟨y, hy, funext fun i => by simp [e i]⟩

theorem inM_mL {m : ℕ} {x : QMat d} : InM (mL q₀ d) m x ↔ ∀ i j, DvdS q₀ m (x i j) := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i j; exact ⟨y i j, hy i j, by simp⟩
  · intro h
    choose y hy e using h
    exact ⟨Matrix.of y, hy, Matrix.ext fun i j => by simp [e i j]⟩

theorem mL_one : (1 : QMat d) ∈ mL q₀ d := fun i j => by
  rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem mL_mul {x y : QMat d} (hx : x ∈ mL q₀ d) (hy : y ∈ mL q₀ d) : x * y ∈ mL q₀ d :=
  fun i j => by
    rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hx i k) (hy k j)

theorem mL_pow {x : QMat d} (hx : x ∈ mL q₀ d) (k : ℕ) : x ^ k ∈ mL q₀ d := by
  induction k with
  | zero => rw [pow_zero]; exact mL_one
  | succ k ih => rw [pow_succ]; exact mL_mul ih hx

theorem InM.mul_r {m : ℕ} {x y : QMat d} (hx : InM (mL q₀ d) m x) (hy : y ∈ mL q₀ d) :
    InM (mL q₀ d) m (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx; exact ⟨_, mL_mul ha hy, smul_mul_assoc _ _ _⟩

theorem InM.mul_l {m : ℕ} {x y : QMat d} (hx : x ∈ mL q₀ d) (hy : InM (mL q₀ d) m y) :
    InM (mL q₀ d) m (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hy; exact ⟨_, mL_mul hx ha, mul_smul_comm _ _ _⟩

theorem inM_pow_sub {m : ℕ} {x y : QMat d} (hx : x ∈ mL q₀ d) (hy : y ∈ mL q₀ d)
    (h : InM (mL q₀ d) m (x - y)) (k : ℕ) : InM (mL q₀ d) m (x ^ k - y ^ k) := by
  induction k with
  | zero => simpa using InM.zero
  | succ k ih =>
    rw [show x ^ (k + 1) - y ^ (k + 1) = (x ^ k - y ^ k) * x + y ^ k * (x - y) by
      rw [pow_succ, pow_succ]; noncomm_ring]
    exact (ih.mul_r hx).add (h.mul_l (mL_pow hy k))

theorem nsmul_smul_int {V : Type*} [AddCommGroup V] [Module ℚ V] {c : ℕ} {a : ℚ} {z : ℤ}
    (h : (z : ℚ) = c * a) (x : V) : c • a • x = z • x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← h, Int.cast_smul_eq_zsmul]

/-- A fixed polynomial without constant term. -/
theorem exists_poly_bnd (q₀ d N : ℕ) (a : ℕ → ℚ) : ∃ c : ℕ, 0 < c ∧ ∀ m (x y : QMat d),
    x ∈ mL q₀ d → y ∈ mL q₀ d → InM (mL q₀ d) m (x - y) →
    InM (mL q₀ d) m (c • ((∑ k ∈ range N, a k • x ^ (k + 1)) - ∑ k ∈ range N, a k • y ^ (k + 1))) := by
  obtain ⟨c, hc, z, hz⟩ := clear_den fun k : Fin N => a k
  refine ⟨c, hc, fun m x y hx hy h => ?_⟩
  rw [← sum_sub_distrib, smul_sum]
  refine InM.sum fun k hk => ?_
  rw [← smul_sub, nsmul_smul_int (hz ⟨k, mem_range.1 hk⟩)]
  exact (inM_pow_sub hx hy h _).zsmul _

/-- The same for arguments with a fixed denominator `b`. -/
theorem exists_poly_bnd' (q₀ d N b : ℕ) (hb : 0 < b) (a : ℕ → ℚ) : ∃ c : ℕ, 0 < c ∧
    ∀ m (x y : QMat d), b • x ∈ mL q₀ d → b • y ∈ mL q₀ d → InM (mL q₀ d) m (b • (x - y)) →
    InM (mL q₀ d) m (c • ((∑ k ∈ range N, a k • x ^ (k + 1)) - ∑ k ∈ range N, a k • y ^ (k + 1))) := by
  obtain ⟨c, hc, H⟩ := exists_poly_bnd q₀ d N fun k => a k / (b : ℚ) ^ (k + 1)
  have e : ∀ x : QMat d, ∑ k ∈ range N, (a k / (b : ℚ) ^ (k + 1)) • (b • x) ^ (k + 1) =
      ∑ k ∈ range N, a k • x ^ (k + 1) := fun x => sum_congr rfl fun k _ => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_pow, smul_smul, div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hb.ne')
  refine ⟨c, hc, fun m x y hx hy h => ?_⟩
  have := H m _ _ hx hy (by rwa [← smul_sub])
  rwa [e, e] at this

theorem mat_sum (x : QMat d) : x = ∑ i, ∑ j, x i j • Matrix.single i j (1 : ℚ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  simp

theorem vec_sum (x : QVec n) : x = ∑ i, x i • (Pi.single i 1 : QVec n) := by
  conv_lhs => rw [pi_eq_sum_univ' x]

/-- A lattice closed under `ℤ[1/q₀]`. -/
def SClosed (q₀ : ℕ) {W : Type*} [AddCommGroup W] [Module ℚ W] (L : AddSubgroup W) : Prop :=
  ∀ a ∈ sint q₀, ∀ y ∈ L, a • y ∈ L

theorem mL_closed : SClosed q₀ (mL q₀ d) := fun a ha y hy i j => mul_mem ha (hy i j)
theorem vL_closed : SClosed q₀ (vL q₀ n) := fun a ha y hy i => mul_mem ha (hy i)

theorem exists_mL_den (x : QMat d) : ∃ c : ℕ, 0 < c ∧ c • x ∈ mL q₀ d := by
  obtain ⟨c, hc, z, hz⟩ := clear_den fun ij : Fin d × Fin d => x ij.1 ij.2
  refine ⟨c, hc, fun i j => ?_⟩
  have := hz (i, j)
  rw [Matrix.smul_apply, nsmul_eq_mul, ← this]; exact intCast_mem _ _

theorem exists_vL_den (x : QVec n) : ∃ c : ℕ, 0 < c ∧ c • x ∈ vL q₀ n := by
  obtain ⟨c, hc, z, hz⟩ := clear_den x
  refine ⟨c, hc, fun i => ?_⟩
  rw [Pi.smul_apply, nsmul_eq_mul, ← hz i]; exact intCast_mem _ _

/-- A common multiple for finitely many properties inherited by multiples. -/
theorem exists_common {ι : Type*} [Fintype ι] {P : ι → ℕ → Prop}
    (hP : ∀ i c k, P i c → P i (k * c)) (h : ∀ i, ∃ c, 0 < c ∧ P i c) :
    ∃ c, 0 < c ∧ ∀ i, P i c := by
  choose c hc h using h
  refine ⟨∏ i, c i, prod_pos fun i _ => hc i, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem c (mem_univ i)
  rw [hk, mul_comm]; exact hP i _ k (h i)

theorem common_nsmul {ι : Type*} [Fintype ι] {W : Type*} [AddCommGroup W] {L : AddSubgroup W}
    (f : ι → W) (h : ∀ i, ∃ c : ℕ, 0 < c ∧ c • f i ∈ L) : ∃ c : ℕ, 0 < c ∧ ∀ i, c • f i ∈ L :=
  exists_common (P := fun i c => c • f i ∈ L) (fun i c k h => by
    rw [mul_smul]; exact L.nsmul_mem h k) h

theorem bnd_of_mem {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {L : AddSubgroup V} {L' : AddSubgroup W} {c : ℕ} (f : V →ₗ[ℚ] W) (h : ∀ x ∈ L, c • f x ∈ L') :
    Bnd L L' c f := by
  rintro m _ ⟨y, hy, rfl⟩
  exact ⟨_, h y hy, by rw [map_nsmul, smul_comm]⟩

theorem exists_bnd_m {W : Type*} [AddCommGroup W] [Module ℚ W] {L : AddSubgroup W}
    (hL : SClosed q₀ L) (hden : ∀ y, ∃ c : ℕ, 0 < c ∧ c • y ∈ L) (f : QMat d →ₗ[ℚ] W) :
    ∃ c, 0 < c ∧ Bnd (mL q₀ d) L c f := by
  obtain ⟨c, hc, h⟩ := common_nsmul (fun ij : Fin d × Fin d => f (Matrix.single ij.1 ij.2 1))
    fun _ => hden _
  refine ⟨c, hc, bnd_of_mem f fun x hx => ?_⟩
  rw [mat_sum x, map_sum, smul_sum]
  refine L.sum_mem fun i _ => ?_
  rw [map_sum, smul_sum]
  refine L.sum_mem fun j _ => ?_
  rw [map_smul, smul_comm]; exact hL _ (hx i j) _ (h (i, j))

theorem exists_bnd_v {W : Type*} [AddCommGroup W] [Module ℚ W] {L : AddSubgroup W}
    (hL : SClosed q₀ L) (hden : ∀ y, ∃ c : ℕ, 0 < c ∧ c • y ∈ L) (f : QVec n →ₗ[ℚ] W) :
    ∃ c, 0 < c ∧ Bnd (vL q₀ n) L c f := by
  obtain ⟨c, hc, h⟩ := common_nsmul (fun i : Fin n => f (Pi.single i 1)) fun _ => hden _
  refine ⟨c, hc, bnd_of_mem f fun x hx => ?_⟩
  rw [vec_sum x, map_sum, smul_sum]
  refine L.sum_mem fun i _ => ?_
  rw [map_smul, smul_comm]; exact hL _ (hx i) _ (h i)

/-! ### Reduction of vectors -/

variable {Q : ℕ}

theorem ratMod_sint (hQ : Q ∈ moduli q₀) {a : ℚ} (ha : a ∈ sint q₀) :
    ratMod Q a = sintMod hQ.2 ⟨a, ha⟩ := rfl

theorem redV_add' (hQ : Q ∈ moduli q₀) {x y : QVec n} (hx : x ∈ vL q₀ n) (hy : y ∈ vL q₀ n) :
    redV Q (x + y) = redV Q x + redV Q y := funext fun i =>
  map_add (sintMod hQ.2) ⟨_, hx i⟩ ⟨_, hy i⟩

theorem redV_zero' (hQ : Q ∈ moduli q₀) : redV Q (0 : QVec n) = 0 := funext fun _ =>
  map_zero (sintMod hQ.2)

theorem redV_nsmul' (hQ : Q ∈ moduli q₀) {x : QVec n} (hx : x ∈ vL q₀ n) (k : ℕ) :
    redV Q (k • x) = k • redV Q x := funext fun i =>
  map_nsmul (sintMod hQ.2) k ⟨_, hx i⟩

theorem redV_eq_iff' (hQ : Q ∈ moduli q₀) {x y : QVec n} (hx : x ∈ vL q₀ n) (hy : y ∈ vL q₀ n) :
    redV Q x = redV Q y ↔ InM (vL q₀ n) Q (x - y) := by
  rw [inM_vL, funext_iff]
  refine forall_congr' fun i => ?_
  have := Expansion.dv_iff_dvdS.symm.trans (Expansion.dv_sint_iff hQ (x := ⟨_, hx i⟩ - ⟨_, hy i⟩))
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

theorem redV_int (hQ : Q ∈ moduli q₀) (z : Fin n → ℤ) :
    redV Q (fun i => (z i : ℚ)) = fun i => (z i : ZMod Q) := funext fun i =>
  map_intCast (sintMod hQ.2) (z i)

theorem int_vL (z : Fin n → ℤ) : (fun i => (z i : ℚ)) ∈ vL q₀ n := fun i => intCast_mem _ _

theorem redV_bil (hQ : Q ∈ moduli q₀) {a b e : ℕ} (C : Fin a → Fin b → Fin e → ℤ) {u : QVec a}
    {v : QVec b} (hu : u ∈ vL q₀ a) (hv : v ∈ vL q₀ b) :
    bil C u v ∈ vL q₀ e ∧ redV Q (bil C u v) = bil C (redV Q u) (redV Q v) := by
  let w := bil C (fun i => (⟨u i, hu i⟩ : sint q₀)) (fun j => ⟨v j, hv j⟩)
  have e1 : bil C u v = fun k => (w k : ℚ) := funext fun k => by simp [w, bil]
  rw [e1]
  refine ⟨fun k => (w k).2, funext fun k => ?_⟩
  change sintMod hQ.2 (w k) = _
  simp only [w, bil, map_sum, map_mul, map_intCast]; rfl

/-! ### Coordinates on a layer -/

/-- Coordinates on `W ⧸ W'`, indexed by their rank. -/
structure LayC (W W' : Submodule ℚ (QMat d)) (n : ℕ) where
  co : QMat d →ₗ[ℚ] QVec n
  emb : QVec n →ₗ[ℚ] QMat d
  co_emb : ∀ v, co (emb v) = v
  emb_mem : ∀ v, emb v ∈ W
  co_zero : ∀ x ∈ W', co x = 0
  sub_mem : ∀ x ∈ W, x - emb (co x) ∈ W'

theorem LayC.co_eq {W W' : Submodule ℚ (QMat d)} (C : LayC W W' n) {x y : QMat d}
    (h : x - y ∈ W') : C.co x = C.co y := by
  rw [← sub_eq_zero, ← map_sub, C.co_zero _ h]

/-- Coordinates from a prescribed map. -/
theorem nonempty_layC_of {W W' : Submodule ℚ (QMat d)} (ψ : QMat d →ₗ[ℚ] QVec n)
    (hs : ∀ v, ∃ x ∈ W, ψ x = v) (hk : ∀ x ∈ W, ψ x = 0 ↔ x ∈ W') (hle : W' ≤ W) :
    ∃ C : LayC W W' n, C.co = ψ := by
  obtain ⟨s, hs'⟩ := (ψ ∘ₗ W.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨x, hx, e⟩ := hs v; ⟨⟨x, hx⟩, e⟩)
  have e : ∀ v, ψ (W.subtype (s v)) = v := fun v => LinearMap.congr_fun hs' v
  exact ⟨⟨ψ, W.subtype ∘ₗ s, e, fun v => (s v).2, fun x hx => (hk x (hle hx)).2 hx,
    fun x hx => (hk _ (sub_mem hx (s _).2)).1 (by
      change ψ (x - W.subtype (s (ψ x))) = 0
      rw [map_sub, e, sub_self])⟩, rfl⟩

/-- Some coordinates. -/
theorem exists_layC {W W' : Submodule ℚ (QMat d)} (hle : W' ≤ W) :
    ∃ n, Nonempty (LayC W W' n) := by
  let N := W'.comap W.subtype
  let b := Module.finBasis ℚ (W ⧸ N)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap ∘ₗ N.mkQ)
  have e : ∀ x (hx : x ∈ W), ψ x = b.equivFun (N.mkQ ⟨x, hx⟩) := fun x hx =>
    LinearMap.congr_fun hψ ⟨x, hx⟩
  obtain ⟨C, -⟩ := nonempty_layC_of ψ (fun v => by
    obtain ⟨x, hx⟩ := N.mkQ_surjective (b.equivFun.symm v)
    exact ⟨x, x.2, by rw [e x x.2, hx, LinearEquiv.apply_symm_apply]⟩) (fun x hx => by
    rw [e x hx, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl) hle
  exact ⟨_, ⟨C⟩⟩

end

end ProductTheory.Ret
