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

public import ThinPart.LevelTheory.LapOp
public import ThinPart.GapTheory.PolyDense

@[expose] public section

set_option linter.all false

/-!
# Nonvanishing of the determinant of the Laplacian

`lapDet` has degree at most `n²` in each member of the family. For the exponentials of a
Cartan family its kernel consists of the matrices commuting with the Lie algebra, so on every
block of the adjoint group, and hence on every lattice, some family of `n` elements has
nonzero `lapDet`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix Finset ThinPart Shared GapTheory
open NormedSpace (exp)

noncomputable section

/-! ### Degree -/

section Degree

variable {F G ι : Type*} [Field F] [Group G] [Fintype ι] [DecidableEq ι] {n : ℕ}
  (ρ : G →* Matrix (Fin n) (Fin n) F)

theorem polyFun_sand (a b : Fin n × Fin n) :
    (fun g => sand (ρ g) (ρ g⁻¹) a b) ∈ polyFun F ρ 2 F ∧
      (fun g => sand (ρ g⁻¹) (ρ g) a b) ∈ polyFun F ρ 2 F := by
  have p := polyFun_pos (F := F) (ρ := ρ) (le_refl 1)
  have q := polyFun_neg (F := F) (ρ := ρ) (le_refl 1)
  exact ⟨polyFun_mul (polyFun_map p (entryLinearMap F F a.1 b.1))
      (polyFun_map q (entryLinearMap F F b.2 a.2)),
    polyFun_mul (polyFun_map q (entryLinearMap F F a.1 b.1))
      (polyFun_map p (entryLinearMap F F b.2 a.2))⟩

/-- The degree of `lapDet` in each variable. -/
def lapDeg (n : ℕ) : ℕ := n * n * 2

theorem polyFun_lapDet (v : ι → G) (i : ι) :
    (fun g => lapDet ρ (Function.update v i g)) ∈ polyFun F ρ (lapDeg n) F := by
  have := polyFun_det (F := F) (ρ := ρ) (q := 2) (M := fun g => lapMat ρ (Function.update v i g))
    fun a b => by
      obtain ⟨h1, h2⟩ := polyFun_sand ρ a b
      set R := (∑ j ∈ univ.erase i, lap1Mat ρ (v j)) + trOp F n
      set o := (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) F) a b
      refine polyFun_congr (add_mem (add_mem h1 h2) (polyFun_const (R a b - 2 * o))) fun g => ?_
      have e : lapMat ρ (Function.update v i g) = lap1Mat ρ g + R := by
        rw [lapMat, ← add_sum_erase _ _ (mem_univ i), Function.update_self, add_assoc,
          sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
      simp only [e, o, Pi.add_apply, lap1Mat, Matrix.add_apply, Matrix.sub_apply]
      ring
  simpa [lapDeg, lapDet] using this

end Degree

/-! ### Positivity for symmetric exponentials -/

section Symm

variable {m : Type*} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ}

theorem dot_pow_symm (hB : Bᵀ = B) (k : ℕ) (u v : m → ℝ) :
    (B ^ k *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (B ^ k *ᵥ v) :=
  dot_mulVec_symm (by rw [transpose_pow, hB]) u v

theorem hasSum_dot_mexp (B : Matrix m m ℝ) (u : m → ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (u ⬝ᵥ (B ^ k *ᵥ u))) (u ⬝ᵥ (exp B *ᵥ u)) := by
  let φ : Matrix m m ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X => u ⬝ᵥ (X *ᵥ u)
      map_add' := fun X Y => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c X => by rw [smul_mulVec, dotProduct_smul]; rfl }
  have h : HasSum (fun k : ℕ => φ (((k.factorial : ℝ)⁻¹) • B ^ k)) (φ (exp B)) :=
    (hasSum_mexp B).map φ.toAddMonoidHom φ.continuous_of_finiteDimensional
  convert h using 2 with k
  exact (φ.map_smul _ _).symm

/-- The quadratic form of `exp B + exp (-B) - 2`. -/
theorem dot_mexp_cosh (hB : Bᵀ = B) (u : m → ℝ) :
    nsq (B *ᵥ u) ≤ u ⬝ᵥ ((exp B *ᵥ u - u) + (exp (-B) *ᵥ u - u)) := by
  have h := (hasSum_dot_mexp B u).add (hasSum_dot_mexp (-B) u)
  have h' := h.sub (hasSum_ite_eq 0 (2 * nsq u))
  have hsq : ∀ k, u ⬝ᵥ (B ^ (k + k) *ᵥ u) = nsq (B ^ k *ᵥ u) := fun k => by
    rw [pow_add, ← mulVec_mulVec, nsq, dot_pow_symm hB]
  have key := le_hasSum h' 2 fun k _ => by
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [Even.neg_pow ⟨l, two_mul l⟩, two_mul, hsq]
      rcases l with _ | l
      · simp; linarith
      · simp only [show l + 1 + (l + 1) ≠ 0 by omega, ite_false, sub_zero]
        have := nsq_nonneg (B ^ (l + 1) *ᵥ u); positivity
    · rw [Odd.neg_pow ⟨l, rfl⟩]; simp [neg_mulVec]
  have e : u ⬝ᵥ ((exp B *ᵥ u - u) + (exp (-B) *ᵥ u - u)) =
      u ⬝ᵥ (exp B *ᵥ u) + u ⬝ᵥ (exp (-B) *ᵥ u) - 2 * nsq u := by
    simp only [dotProduct_add, dotProduct_sub, nsq]; ring
  rw [e]
  refine le_trans (le_of_eq ?_) key
  rw [Even.neg_pow even_two, show (2 : ℕ) = 1 + 1 from rfl, hsq, pow_one]
  simp [Nat.factorial]; ring

variable {G ι κ : Type*} [Group G] [Fintype ι] [Fintype κ] {τ : G →* Matrix m m ℝ}
  (C : CartanFam ι τ)

/-- If the Laplacian of the exponentials of a Cartan family kills `u`, so does the family. -/
theorem mem_fixA_of_lap (t : κ → G) (ht : ∀ j, t j = 1 ∨ ∃ i, t j = C.ex i 1)
    (hs : ∀ i, ∃ j, t j = C.ex i 1) {u : m → ℝ}
    (hu : ∑ j, ((τ (t j) *ᵥ u - u) + (τ (t j)⁻¹ *ᵥ u - u)) = 0) : u ∈ fixA C.A := by
  have e : ∀ i, (τ (C.ex i 1) *ᵥ u - u) + (τ (C.ex i 1)⁻¹ *ᵥ u - u) =
      (exp (C.A i) *ᵥ u - u) + (exp (-C.A i) *ᵥ u - u) := fun i => by
    have h : τ (C.ex i 1) = exp (C.A i) := by rw [C.ex_spec, one_smul]
    rw [rep_inv_eq h, h]
  have h0 : u ⬝ᵥ ∑ j, ((τ (t j) *ᵥ u - u) + (τ (t j)⁻¹ *ᵥ u - u)) = 0 := by
    rw [hu, dotProduct_zero]
  rw [dotProduct_sum, sum_eq_zero_iff_of_nonneg fun j _ => ?_] at h0
  · refine mem_fixA.2 fun i => nsq_eq_zero.1 (le_antisymm ?_ (nsq_nonneg _))
    obtain ⟨j, hj⟩ := hs i
    have := h0 j (mem_univ j)
    rw [hj, e] at this
    exact this ▸ dot_mexp_cosh (C.symm i) u
  · rcases ht j with hj | ⟨i, hj⟩
    · simp [hj]
    · rw [hj, e]; exact (nsq_nonneg _).trans (dot_mexp_cosh (C.symm i) u)

end Symm

/-! ### The family -/

variable {A : Amb} {P : Arith A}

theorem card_cartan_le (A : Amb) : Module.finrank ℝ (symP (coords A).L) ≤ A.n := by
  refine (Submodule.finrank_mono (inf_le_left : symP (coords A).L ≤ (coords A).L)).trans ?_
  exact (LinearMap.finrank_range_le (coords A).adK).trans (by simp)

/-- The exponentials of the Cartan family, padded by `1`. -/
def cartanTuple (A : Amb) (j : Fin A.n) : A.G :=
  if h : (j : ℕ) < Module.finrank ℝ (symP (coords A).L) then (cartanFam A).ex ⟨j, h⟩ 1 else 1

/-- The Laplacian of a family acting on real matrices in the coordinates `coords A`. -/
def lapR (t : Fin A.n → A.G) (X : Mat A.n ℝ) : Mat A.n ℝ := lap (coords A).rep t X

theorem commute_of_lapR {X : Mat A.n ℝ} (hX : lapR (cartanTuple A) X = 0) (v : Vec A.n ℝ) :
    Commute X ((coords A).adK v) := by
  let C := (cartanFam A).map (Transport.conj (coords A).rep)
  have hfix : flat _ X ∈ fixA C.A := by
    refine mem_fixA_of_lap C (cartanTuple A) (fun j => ?_) (fun i => ⟨⟨i, i.2.trans_le
      (card_cartan_le A)⟩, dite_eq_left i.2⟩) ?_
    · unfold cartanTuple; split_ifs with h
      exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
    · have := congrArg (flat (Fin A.n)) hX
      rw [lapR, lap, map_sum, map_zero] at this
      simp only [lap1, map_add, map_sub] at this
      simp only [conjRep_mulVec]; exact this
  have hv : adMat ((coords A).adK v) ∈ lieSpan C.A :=
    map_mem_lieSpan (Transport.conj (coords A).rep).D (Transport.conj (coords A).rep).map_brk
      (by rw [lieSpan_cartanFam]; exact (coords A).adK_mem v)
  have := lieSpan_fix hv hfix
  rw [adMat_mulVec, LinearEquiv.map_eq_zero_iff, brk, sub_eq_zero] at this
  exact this.symm

open OrbitGeom (cplx blk locRep realC commute_idem_mat commute_realC_of_ad)

/-- A real-linear projection of complex matrices. -/
def partR {n : ℕ} (φ : ℂ →ₗ[ℝ] ℝ) : Mat n ℂ →+ Mat n ℝ where
  toFun Z := Z.map φ
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp

theorem partR_mul_left {n : ℕ} (φ : ℂ →ₗ[ℝ] ℝ) (M : Mat n ℝ) (Z : Mat n ℂ) :
    partR φ (cplx n M * Z) = M * partR φ Z := by
  ext i j
  simp only [partR, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_apply, Matrix.mul_apply, map_sum]
  exact sum_congr rfl fun l _ => φ.map_smul (M i l) (Z l j)

theorem partR_mul_right {n : ℕ} (φ : ℂ →ₗ[ℝ] ℝ) (M : Mat n ℝ) (Z : Mat n ℂ) :
    partR φ (Z * cplx n M) = partR φ Z * M := by
  ext i j
  simp only [partR, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_apply, Matrix.mul_apply, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm]; exact (φ.map_smul (M l j) (Z i l)).trans (mul_comm _ _)

theorem eq_parts {n : ℕ} (Z : Mat n ℂ) :
    Z = cplx n (partR Complex.reLm Z) + Complex.I • cplx n (partR Complex.imLm Z) := by
  ext i j; apply Complex.ext <;> simp [partR, OrbitGeom.cplx_apply]

/-- The adjoint group on complex matrices. -/
def cRep {n : ℕ} {G : Type*} [Group G] (ρ : G →* Mat n ℝ) : G →* Mat n ℂ := (cplx n).toMonoidHom.comp ρ

theorem partR_lap {n : ℕ} {G ι : Type*} [Group G] [Fintype ι] (φ : ℂ →ₗ[ℝ] ℝ)
    (ρ : G →* Mat n ℝ) (t : ι → G) (Z : Mat n ℂ) : partR φ (lap (cRep ρ) t Z) = lap ρ t (partR φ Z) := by
  simp only [lap, lap1, cj, map_sum, map_add, map_sub]
  simp only [show ∀ g, cRep ρ g = cplx n (ρ g) from fun _ => rfl, partR_mul_left, partR_mul_right]

theorem lap_intertwine {n n' : ℕ} {G ι : Type*} [Group G] [Fintype ι]
    {ρ : G →* Mat n ℂ} {ρ' : G →* Mat n' ℂ} (f : Mat n ℂ →+ Mat n' ℂ)
    (hf : ∀ g X, f (cj ρ g X) = cj ρ' g (f X)) (t : ι → G) (X : Mat n ℂ) :
    f (lap ρ t X) = lap ρ' t (f X) := by
  simp only [lap, lap1, map_sum, map_add, map_sub, hf]

/-- The adjoint group as complex matrices. -/
def matC (A : Amb) : A.G →* Mat A.n ℂ where
  toFun g := cplx _ (mat g)
  map_one' := map_one (cplx _)
  map_mul' g h := map_mul (cplx _) (mat g) (mat h)

/-- Conjugation by the change of coordinates. -/
def toK (A : Amb) : Mat A.n ℂ →+* Mat A.n ℂ where
  toFun X := cplx _ (coords A).P * X * cplx _ (coords A).P⁻¹
  map_one' := by rw [mul_one, ← map_mul, (coords A).mul_inv, map_one]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cplx _ (coords A).P⁻¹), ← map_mul, (coords A).inv_mul, map_one,
      Matrix.one_mul]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]

theorem toK_cplx (X : Mat A.n ℝ) : toK A (cplx _ X) = cplx _ ((coords A).cj X) := by
  change _ * _ * _ = cplx _ (_ * _ * _); rw [map_mul, map_mul]

theorem commute_of_lapC {Z : Mat A.n ℂ} (hZ : lap (matC A) (cartanTuple A) Z = 0)
    (v : Vec A.n ℝ) : Commute Z (cplx _ (ad A.c v)) := by
  have h : lap (cRep (coords A).rep) (cartanTuple A) (toK A Z) = 0 := by
    refine (lap_intertwine (toK A).toAddMonoidHom (ρ := matC A) (fun g X => ?_) _ Z).symm.trans
      (by rw [hZ, map_zero])
    change toK A (cplx _ (mat g) * X * cplx _ (mat g⁻¹)) = _
    rw [map_mul, map_mul, toK_cplx, toK_cplx]; rfl
  have hc : ∀ φ, Commute (toK A Z |> partR φ) ((coords A).adK v) := fun φ =>
    commute_of_lapR (by rw [lapR, ← partR_lap, h, map_zero]) v
  have hK : Commute (toK A Z) (toK A (cplx _ (ad A.c v))) := by
    rw [toK_cplx, eq_parts (toK A Z)]
    exact ((hc _).map (cplx _)).add_left (((hc _).map (cplx _)).smul_left _)
  have hinj : Function.Injective (toK A) := fun X Y e => by
    have e' := congrArg (fun W => cplx _ (coords A).P⁻¹ * W * cplx _ (coords A).P) e
    have h1 : cplx _ (coords A).P⁻¹ * cplx _ (coords A).P = 1 := by
      rw [← map_mul, (coords A).inv_mul, map_one]
    change cplx _ _ * (cplx _ _ * X * cplx _ _) * _ = cplx _ _ * (cplx _ _ * Y * cplx _ _) * _ at e'
    simpa only [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (cplx _ (coords A).P), h1,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc (cplx _ (coords A).P⁻¹)] using e'
  exact hinj (by rw [map_mul, map_mul]; exact hK.eq)

/-- **Witness on a block.** -/
theorem lapDet_cartanTuple (σ : OrbitGeom.Pl P.pr) :
    lapDet (locRep (multFree P) σ) (cartanTuple A) ≠ 0 := by
  refine lapDet_ne_zero _ _ fun Y hY => ?_
  set b := blk (multFree P) σ
  let f : Mat P.D ℂ →+ Mat A.n ℂ :=
    { toFun := fun X => b.emb * X * b.pr
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have hE : ∀ g, matC A g * b.emb = b.emb * locRep (multFree P) σ g := fun g =>
    (b.emb_loc (commute_idem_mat (multFree P) g σ)).symm
  have hQ : ∀ g, b.pr * matC A g = locRep (multFree P) σ g * b.pr := fun g => by
    have hc : matC A g * OrbitGeom.idem (realC P.pr) σ = _ * matC A g :=
      (commute_idem_mat (multFree P) g σ).eq
    rw [OrbitGeom.locRep_apply, OrbitGeom.Block.loc, Matrix.mul_assoc _ b.emb, b.emb_pr]
    change _ = b.pr * matC A g * _
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, b.pr_e]
  have hZ : lap (matC A) (cartanTuple A) (f Y) = 0 := by
    rw [← lap_intertwine f (fun g X => ?_), hY, map_zero]
    change b.emb * (_ * X * _) * b.pr = matC A g * (b.emb * X * b.pr) * matC A g⁻¹
    simp only [← Matrix.mul_assoc, hE]
    simp only [Matrix.mul_assoc, hQ]
  obtain ⟨z, hz⟩ := b.exists_loc_eq_smul (commute_realC_of_ad P.pr (commute_of_lapC hZ))
  refine ⟨z, ?_⟩
  rw [← hz]
  change Y = b.pr * (b.emb * Y * b.pr) * b.emb
  simp only [← Matrix.mul_assoc, b.pr_emb, Matrix.one_mul]
  rw [Matrix.mul_assoc, b.pr_emb, Matrix.mul_one]

/-- **Witness in the lattice.** Some family of `n` elements of `Γ` has nonzero `lapDet`. -/
theorem exists_lapDet_ne_zero (r : Rat P) : ∃ t : Fin A.n → P.Γ, lapDet r.σ t ≠ 0 := by
  obtain ⟨σ⟩ := nonempty_pl P
  refine exists_tuple_rat r σ (f := lapDet (locRep (multFree P) σ)) (polyFun_lapDet _)
    (fun t => ?_) ⟨_, lapDet_cartanTuple σ⟩
  rw [← lapDet_map r.σ (σ : P.k →+* ℂ) ((locRep (multFree P) σ).comp P.Γ.subtype)
    (locRep_rat r), lapDet_comp]; rfl

/-! ### Determinant one -/

/-- Automorphisms have determinant `±1`. -/
theorem det_sq_of_aut {F : Type} [Field F] {n : ℕ} {c : Bracket n F} (hc : IsSemisimple c)
    {g h : Mat n F} (H : PreservesBracket c g) (hg : g * h = 1) : g.det ^ 2 = 1 :=
  mul_left_cancel₀ hc.nondeg.ne_zero
    (((IsHom.det_killingMat (c := c) (d := c) H hg (mul_eq_one_comm.1 hg))).trans (mul_one _).symm)

theorem polyFun_det_sq {G : Type*} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) :
    (fun g => (ρ g).det ^ 2 - 1) ∈ polyFun ℂ ρ (2 * (Fintype.card (Fin n) * 1)) ℂ :=
  sub_mem (polyFun_pow (polyFun_det (M := fun g => ρ g) fun i j =>
    polyFun_map (polyFun_pos (F := ℂ) (ρ := ρ) (le_refl 1)) (entryLinearMap ℂ ℂ i j)) 2)
    (polyFun_const 1)

theorem det_sq_locRep (r : Rat P) (σ : OrbitGeom.Pl P.pr) (g : A.G) :
    (locRep (multFree P) σ g).det ^ 2 = 1 := by
  by_contra hne
  obtain ⟨t, ht⟩ := exists_tuple_lat σ P.toLat (ι := Unit)
    (f := fun t => (locRep (multFree P) σ (t ())).det ^ 2 - 1)
    (fun _ _ => polyFun_det_sq _) ⟨fun _ => g, sub_ne_zero.2 hne⟩
  refine ht ?_
  dsimp only
  rw [locRep_rat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_pow]
  rw [det_sq_of_aut P.simple.2.1 (r.aut (t ())) (h := r.σ (t ())⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one])]
  simp

/-- Elements of the lattice have determinant one. -/
theorem det_rat (r : Rat P) (γ : P.Γ) : (r.σ γ).det = 1 := by
  obtain ⟨σ⟩ := nonempty_pl P
  have key : (locRep (multFree P) σ γ).det = 1 := by
    induction (γ : A.G) using expG_induction A.adm.2.1 with
    | hexp x =>
      have e : expG A.adm.2.1 x = expG A.adm.2.1 ((1 / 2 : ℝ) • x) * expG A.adm.2.1 ((1 / 2 : ℝ) • x) :=
        OrbitGeom.mat_injective (by
          rw [OrbitGeom.mat_mul, mat_expG, mat_expG, OrbitGeom.ad_smul, ← mexp_two_smul]; norm_num)
      rw [e, map_mul, det_mul, ← sq, det_sq_locRep r]
    | hmul g h hg hh => rw [map_mul, det_mul, hg, hh, one_mul]
  rw [locRep_rat (σ := σ), ← RingHom.mapMatrix_apply, ← RingHom.map_det] at key
  exact (σ : P.k →+* ℂ).injective (by simpa using key)

end

end LevelTheory
