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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Planes.Block
public import TernaryKernel.Quaternion.Inputs.Use

/-!
# The quaternion groups of the three coordinate planes

`pAlg Z k` is the algebra `(-δ, -c₁c₂)_ℚ` of plane `k` (the plane `⟨e_{k+1}, e_{k+2}⟩`),
`pSetup Z k` its setup with `S = {p}`, `pHom` and `pLoc` the embeddings into `G`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib TernaryKernel NumberField
open Full (Quat SL1 nrd qmap Aniso expo)
open Full.Algebra (coord deep scale std pi)
open scoped Matrix

noncomputable section

/-! ## Positivity -/

theorem dg_pos (Z : Setup) (i : Fin 3) : 0 < dg Z.b₁ Z.b₂ i := by
  fin_cases i
  exacts [one_pos, Z.pos.2.1, Z.pos.2.2]

theorem c1_pos (Z : Setup) (k : Fin 3) : 0 < c1 Z.b₁ Z.b₂ k := by
  rw [← (idx k).1]; exact dg_pos Z _

theorem c2_pos (Z : Setup) (k : Fin 3) : 0 < c2 Z.b₁ Z.b₂ k := by
  rw [← (idx k).2.1]; exact dg_pos Z _

theorem cast_ne {F : Type} [Field F] [CharZero F] {n : ℕ} (h : 0 < n) : (n : F) ≠ 0 :=
  Nat.cast_ne_zero.2 h.ne'

theorem aniso_neg {x y : ℚ} (hx : 0 < x) (hy : 0 < y) : Aniso (-x) (-y) := by
  intro u hu
  simp only [nrd] at hu
  have h0 := sq_nonneg u.re
  have h1 := mul_nonneg hx.le (sq_nonneg u.imI)
  have h2 := mul_nonneg hy.le (sq_nonneg u.imJ)
  have h3 := mul_nonneg (mul_pos hx hy).le (sq_nonneg u.imK)
  have e1 : u.imI ^ 2 = 0 := (mul_eq_zero.1 (by linarith : x * u.imI ^ 2 = 0)).resolve_left hx.ne'
  have e2 : u.imJ ^ 2 = 0 := (mul_eq_zero.1 (by linarith : y * u.imJ ^ 2 = 0)).resolve_left hy.ne'
  have e3 : u.imK ^ 2 = 0 :=
    (mul_eq_zero.1 (by linarith : x * y * u.imK ^ 2 = 0)).resolve_left (mul_pos hx hy).ne'
  have e0 : u.re ^ 2 = 0 := by linarith
  ext <;> simp_all

/-! ## The algebra and its setup -/

variable (Z : Setup) (k : Fin 3)

/-- `(-δ, -c₁c₂)_ℚ`. -/
abbrev pAlg : Full.Alg where
  k := ℚ
  a := -(Z.δ : ℚ)
  b := -((c1 Z.b₁ Z.b₂ k : ℚ) * c2 Z.b₁ Z.b₂ k)
  aniso := aniso_neg (Nat.cast_pos.2 Z.pos.1)
    (mul_pos (Nat.cast_pos.2 (c1_pos Z k)) (Nat.cast_pos.2 (c2_pos Z k)))

/-- The setup of `pAlg Z k` with `S = {p}`. -/
abbrev pSetup : Full.Setup where
  toAlg := pAlg Z k
  O := (Full.Algebra.existsMaxOrder (pAlg Z k)).choose
  maxO := (Full.Algebra.existsMaxOrder (pAlg Z k)).choose_spec
  S := {Z.p}

variable {Z k}

theorem loc_a (v : Place) : algebraMap ℚ (Kv v) (pAlg Z k).a = -(Z.δ : Kv v) := by simp

theorem loc_b (v : Place) : algebraMap ℚ (Kv v) (pAlg Z k).b =
    -((c1 Z.b₁ Z.b₂ k : Kv v) * c2 Z.b₁ Z.b₂ k) := by simp

/-- `pAlg Z k` splits wherever `K` splits. -/
theorem not_ram_of_spl {v : Place} (h : Z.Spl v) : ¬ (pAlg Z k).Ram v := by
  obtain ⟨r, hr⟩ := h
  intro ha
  have := congrArg QuaternionAlgebra.imI (ha ⟨r, 1, 0, 0⟩ (by
    change nrd (⟨r, 1, 0, 0⟩ : Quat (algebraMap ℚ (Kv v) (pAlg Z k).a) _) = 0
    simp only [nrd, loc_a (Z := Z) (k := k) v]
    linear_combination hr))
  exact one_ne_zero this

theorem mem_pS {v : Place} : v ∈ (pSetup Z k).S ↔ v = Z.p := Finset.mem_singleton

variable (Z k) in
theorem pBg : QInputs.Bg (pSetup Z k) :=
  QLib.bg _ (fun v hv => by rw [mem_pS.1 hv]; exact not_ram_of_spl Z.splits)
    (Finset.singleton_nonempty _)

/-! ## The embeddings -/

/-- `G(ℚ_v) ≃ G_v` for `v ≠ p`. -/
def gvE {v : Place} (hv : v ≠ Z.p) : Z.Gloc v ≃* Z.Gv v := MulEquiv.subgroupCongr (Z.GvS_eq hv).symm

@[simp] theorem mat_gvE {v : Place} (hv : v ≠ Z.p) (g : Z.Gloc v) : mat (gvE hv g) = mat g := rfl
@[simp] theorem mat_gvE_symm {v : Place} (hv : v ≠ Z.p) (g : Z.Gv v) :
    mat ((gvE hv).symm g) = mat g := rfl

theorem gv_p (g : Z.Gv Z.p) : g = 1 := by
  have : (g : SL3 (Z.Kloc Z.p)) ∈ (⊥ : Subgroup (SL3 (Z.Kloc Z.p))) := Z.GvS_p ▸ g.2
  exact Subtype.ext (Subgroup.mem_bot.1 this)

theorem inK_one (v : Place) (n : ℕ) : Z.InK v n 1 := (Ksub v Z n).one_mem

theorem inK_at_p (n : ℕ) (g : Z.Gv Z.p) : Z.InK Z.p n g := by rw [gv_p g]; exact inK_one _ _

theorem inK_anti {v : Place} {m n : ℕ} {g : Z.Gv v} (h : m ≤ n) (hg : Z.InK v n g) :
    Z.InK v m g := LDp.mono hg (Int.ofNat_le.2 h)

variable (Z k) in
/-- The global embedding. -/
def pHom : (pAlg Z k).G →* Z.G := putHom (F := ℚ) (δ := Z.δ) (b₁ := Z.b₁) (b₂ := Z.b₂) k rfl rfl

variable (Z k) in
/-- The embedding into `G(ℚ_v)`, at every place. -/
def pGloc (v : Place) : (pAlg Z k).Gv v →* Z.Gloc v :=
  putHom (F := Kv v) (δ := Z.δ) (b₁ := Z.b₁) (b₂ := Z.b₂) k (loc_a v) (loc_b v)

open Classical in
variable (Z k) in
/-- The local embedding; trivial at `p`. -/
def pLoc (v : Place) : (pAlg Z k).Gv v →* Z.Gv v :=
  if hv : v = Z.p then 1 else (gvE hv).toMonoidHom.comp (pGloc Z k v)

theorem mat_pHom (u : (pAlg Z k).G) : mat (pHom Z k u) = put k (bk Z.b₁ Z.b₂ k u.val) := rfl

theorem mat_pGloc {v : Place} (u : (pAlg Z k).Gv v) :
    mat (pGloc Z k v u) = put k (bk Z.b₁ Z.b₂ k u.val) := rfl

theorem pLoc_eq {v : Place} (hv : v ≠ Z.p) (u : (pAlg Z k).Gv v) :
    pLoc Z k v u = gvE hv (pGloc Z k v u) := by
  unfold pLoc; rw [dite_eq_right hv]; rfl

theorem mat_pLoc {v : Place} (hv : v ≠ Z.p) (u : (pAlg Z k).Gv v) :
    mat (pLoc Z k v u) = put k (bk Z.b₁ Z.b₂ k u.val) := by rw [pLoc_eq hv]; rfl

theorem pHom_inj : Function.Injective (pHom Z k) := putHom_inj k rfl rfl (cast_ne (c1_pos Z k))

theorem mem_range_pHom (g : Z.G) : g ∈ (pHom Z k).range ↔ Fix k (mat g) :=
  mem_range_putHom k rfl rfl (cast_ne (dg_pos Z k)) (cast_ne (c1_pos Z k)) g

theorem mem_range_pGloc {v : Place} (g : Z.Gloc v) : g ∈ (pGloc Z k v).range ↔ Fix k (mat g) :=
  mem_range_putHom k _ _ (cast_ne (dg_pos Z k)) (cast_ne (c1_pos Z k)) g

theorem pLoc_inj {v : Place} (hv : v ≠ Z.p) : Function.Injective (pLoc Z k v) := fun u w h => by
  rw [pLoc_eq hv, pLoc_eq hv] at h
  exact putHom_inj k _ _ (cast_ne (c1_pos Z k)) ((gvE hv).injective h)

theorem mem_range_pLoc {v : Place} (hv : v ≠ Z.p) (g : Z.Gv v) :
    g ∈ (pLoc Z k v).range ↔ Fix k (mat g) := by
  change _ ↔ Fix k (mat ((gvE hv).symm g))
  rw [← mem_range_pGloc]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, by rw [pLoc_eq hv, MulEquiv.symm_apply_apply]⟩
  · rintro ⟨u, hu⟩; exact ⟨u, by rw [pLoc_eq hv, hu, MulEquiv.apply_symm_apply]⟩

theorem toLoc_pHom (v : Place) (u : (pAlg Z k).G) :
    Z.toLoc v (pHom Z k u) = pLoc Z k v ((pAlg Z k).toLoc v u) := by
  by_cases hv : v = Z.p
  · subst hv; rw [gv_p (Z.toLoc _ _), gv_p (pLoc _ _ _ _)]
  · apply mat_inj
    change Z.lval _ = _
    rw [lval_toLoc hv, mat_pLoc hv]
    exact map_put _ k u.val

/-! ## Depths -/

section Depth

variable {v : Place} {a b : Kv v}

/-- Every coordinate has depth `n`. -/
def CDp (n : ℤ) (x : Quat a b) : Prop := ∀ i, VDeep v n (coord x i)

theorem cdp_mono {m n : ℤ} {x : Quat a b} (h : CDp n x) (hmn : m ≤ n) : CDp m x :=
  fun i => VDeep.mono (h i) hmn

theorem cdp_smul {c : Kv v} {e n : ℤ} (hc : Valued.v c = WithZero.exp (-e)) {x : Quat a b} :
    CDp (e + n) (c • x) ↔ CDp n x :=
  forall_congr' fun i => by rw [Full.Algebra.coord_smul]; exact vdeep_mul_of_eq hc

theorem cdp_std {x : Quat a b} : x ∈ std (Full.Ov v) a b ↔ CDp 0 x :=
  Full.Algebra.mem_std_ov.trans (forall_congr' fun _ => Full.Algebra.vdeep_zero.symm)

theorem val_pi_pow (v : Place) (n : ℕ) : Valued.v (pi v ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, Full.Algebra.val_pi, ← WithZero.exp_nsmul]; simp

theorem cdp_deep {n : ℕ} {x : Quat a b} : x ∈ deep n (std (Full.Ov v) a b) ↔ CDp n x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := (cdp_smul (n := 0) (val_pi_pow v n)).2 (cdp_std.1 hy)
    rwa [add_zero] at this
  · intro h
    refine (Full.Algebra.mem_scale_iff (Full.Algebra.pi_pow_ne v n)).2 (cdp_std.2 ?_)
    rw [← cdp_smul (val_pi_pow v n), add_zero, smul_inv_smul₀ (Full.Algebra.pi_pow_ne v n)]
    exact h

/-- `m` sandwiches `L` between multiples of the standard lattice. -/
def Sand (m : ℕ) (L : Submodule (Full.Ov v) (Quat a b)) : Prop :=
  (∀ x, CDp 0 x → (m : Kv v) • x ∈ L) ∧ ∀ x ∈ L, CDp 0 ((m : Kv v) • x)

theorem deep_le_of_sand {m : ℕ} (hm : m ≠ 0) {L : Submodule (Full.Ov v) (Quat a b)}
    (h : Sand m L) {n : ℕ} {x : Quat a b} (hx : CDp (n + m.factorization v.prime : ℕ) x) :
    x ∈ deep n L := by
  have hm' : (m : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hp := Full.Algebra.pi_pow_ne v n
  refine ⟨(pi v ^ n)⁻¹ • x, ?_, smul_inv_smul₀ hp x⟩
  have h1 : CDp (m.factorization v.prime) ((pi v ^ n)⁻¹ • x) := by
    rw [← cdp_smul (val_pi_pow v n), smul_inv_smul₀ hp]; exact_mod_cast hx
  have h2 : CDp 0 ((m : Kv v)⁻¹ • (pi v ^ n)⁻¹ • x) := by
    rw [← cdp_smul (valued_natCast hm), add_zero, smul_inv_smul₀ hm']; exact h1
  have := h.1 _ h2
  rwa [smul_inv_smul₀ hm'] at this

theorem cdp_of_deep {m : ℕ} (hm : m ≠ 0) {L : Submodule (Full.Ov v) (Quat a b)}
    (h : Sand m L) {n : ℕ} {x : Quat a b}
    (hx : x ∈ deep (n + m.factorization v.prime) L) : CDp n x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 := (cdp_smul (val_pi_pow v (n + m.factorization v.prime))).2 (h.2 y hy)
  rw [add_zero, smul_comm, Nat.cast_add, add_comm] at h1
  exact (cdp_smul (valued_natCast hm)).1 h1

end Depth

/-- A global sandwich for the order of any quaternion setup over `ℚ`. -/
theorem exists_sand {a b : ℚ} (O : Submodule (𝓞 ℚ) (Quat a b)) (hO : Full.IsOrder O) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ v : Place, Sand m (Full.Algebra.comp v O) := by
  obtain ⟨r, hr, h1, h2⟩ := (Full.Algebra.isOrder_iff.1 hO).toIsLat.sandwich'
  obtain ⟨z, rfl⟩ := exists_int_eq r
  have hz : z ≠ 0 := fun e => hr (by simp [e])
  have e : ((z : 𝓞 ℚ) : ℚ) = z := by simp
  rw [e] at h1 h2
  refine ⟨z.natAbs, Int.natAbs_ne_zero.2 hz, fun v => ?_⟩
  obtain ⟨l1, l2⟩ := Full.Algebra.comp_sandwich h1 h2 v
  rw [map_intCast] at l1 l2
  have a1 : ∀ x, CDp 0 x → (z : Kv v) • x ∈ Full.Algebra.comp v O :=
    fun x hx => l1 (Full.Algebra.smul_mem_scale _ (cdp_std.2 hx))
  have a2 : ∀ x ∈ Full.Algebra.comp v O, CDp 0 ((z : Kv v) • x) :=
    fun x hx => cdp_std.1 (l2 (Full.Algebra.smul_mem_scale _ hx))
  rcases Int.natAbs_eq z with h | h
  · have : (z.natAbs : Kv v) = z := by rw [← Int.cast_natCast, ← h]
    rw [Sand, this]; exact ⟨a1, a2⟩
  · have : (z.natAbs : Kv v) = -z := by rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [Sand, this]
    refine ⟨fun x hx => ?_, fun x hx i => ?_⟩
    · rw [neg_smul]; exact neg_mem (a1 x hx)
    · rw [neg_smul, Full.Algebra.coord_neg]; exact VDeep.neg (a2 x hx i)

/-! ### Depth of the block -/

section BDepth

variable {v : Place} {δ : ℕ} {a b : Kv v}

/-- Every entry of the block has depth `n`. -/
def BDp (n : ℤ) (A : B2 (QA (Kv v) δ)) : Prop := QDp n A.p ∧ QDp n A.q ∧ QDp n A.r ∧ QDp n A.s

theorem ldp_put {n : ℤ} (k : Fin 3) (A : B2 (QA (Kv v) δ)) :
    LDp n (put k A - 1) ↔ BDp n ⟨A.p - 1, A.q, A.r, A.s - 1⟩ := by
  rw [← put_one k]
  obtain ⟨-, -, -, -, -, hall⟩ := idx (b₁ := 0) (b₂ := 0) k
  have e : get k (put k A - put k B2.one) = ⟨A.p - 1, A.q, A.r, A.s - 1⟩ := by
    fin_cases k <;> simp [get, put, blk, top, B2.one]
  have z : ∀ i j, (i = k ∨ j = k) → (put k A - put k B2.one : M3 (QA (Kv v) δ)) i j = 0 := by
    intro i j h
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [put, blk, top, B2.one]
  rw [← e, get_eq]
  refine ⟨fun h => ⟨h _ _, h _ _, h _ _, h _ _⟩, fun ⟨h1, h2, h3, h4⟩ i j => ?_⟩
  by_cases hij : i = k ∨ j = k
  · rw [z i j hij]; exact qdp_zero n
  rw [not_or] at hij
  rcases (hall i).resolve_left hij.1 with rfl | rfl <;>
    rcases (hall j).resolve_left hij.2 with rfl | rfl
  exacts [h1, h2, h3, h4]

theorem bdp_of_cdp {n : ℤ} (c₁ c₂ : ℕ) {u : Quat a b} (h : CDp n (u - 1)) :
    BDp (δ := δ) n ⟨(bq (c₁ : Kv v) c₂ u).p - 1, (bq (c₁ : Kv v) c₂ u).q,
      (bq (c₁ : Kv v) c₂ u).r, (bq (c₁ : Kv v) c₂ u).s - 1⟩ := by
  obtain ⟨h0, h1, h2, h3⟩ := Full.Algebra.forall_coord.1 h
  simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
    QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, sub_zero] at h0 h1 h2 h3
  simp only [BDp, QDp, bq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, sub_zero]
  exact ⟨⟨h0, VDeep.neg h1⟩, ⟨VDeep.mul0 (vdeep_natCast _) h2, VDeep.neg (VDeep.mul0 (vdeep_natCast _) h3)⟩,
    ⟨VDeep.neg (VDeep.mul0 (vdeep_natCast _) h2), VDeep.neg (VDeep.mul0 (vdeep_natCast _) h3)⟩, ⟨h0, h1⟩⟩

theorem cdp_of_bdp {n : ℕ} {c₁ : ℕ} (hc : c₁ ≠ 0) (c₂ : ℕ) {u : Quat a b}
    (h : BDp (δ := δ) (n + c₁.factorization v.prime : ℕ) ⟨(bq (c₁ : Kv v) c₂ u).p - 1,
      (bq (c₁ : Kv v) c₂ u).q, (bq (c₁ : Kv v) c₂ u).r, (bq (c₁ : Kv v) c₂ u).s - 1⟩) :
    CDp n (u - 1) := by
  simp only [BDp, QDp, bq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, sub_zero] at h
  obtain ⟨-, -, ⟨h2, h3⟩, ⟨h0, h1⟩⟩ := h
  have h2' := VDeep.neg h2
  have h3' := VDeep.neg h3
  rw [neg_neg, Nat.cast_add, add_comm] at h2' h3'
  have hle : (n : ℤ) ≤ (n + c₁.factorization v.prime : ℕ) := by omega
  refine Full.Algebra.forall_coord.2 ?_
  simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
    QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, sub_zero]
  exact ⟨VDeep.mono h0 hle, VDeep.mono h1 hle, (vdeep_mul_of_eq (valued_natCast hc)).1 h2',
    (vdeep_mul_of_eq (valued_natCast hc)).1 h3'⟩

end BDepth

/-- `m` compares the two filtrations of plane `k` in both directions. -/
def Cmp (Z : Setup) (k : Fin 3) (m : ℕ) : Prop :=
  m ≠ 0 ∧ ∀ v : Place, v ≠ Z.p → ∀ (n : ℕ) (u : (pAlg Z k).Gv v),
    ((pSetup Z k).InK v (n + m.factorization v.prime) u → Z.InK v n (pLoc Z k v u)) ∧
    (Z.InK v (n + m.factorization v.prime) (pLoc Z k v u) → (pSetup Z k).InK v n u)

variable (Z k) in
theorem exists_cmp : ∃ m, Cmp Z k m := by
  obtain ⟨m, hm, hs⟩ := exists_sand (pSetup Z k).O (pSetup Z k).isOrder
  have hc := (c1_pos Z k).ne'
  refine ⟨m * c1 Z.b₁ Z.b₂ k, mul_ne_zero hm hc, fun v hv n u => ?_⟩
  rw [Nat.factorization_mul hm hc, Finsupp.add_apply]
  have e : ∀ n : ℕ, Z.InK v n (pLoc Z k v u) ↔ LDp n (put k (bk Z.b₁ Z.b₂ k u.val) - 1) :=
    fun n => by rw [inK_iff, mat_pLoc hv]
  rw [e, e, ldp_put, ldp_put, Full.Algebra.inK_iff, Full.Algebra.inK_iff]
  constructor
  · intro h
    exact bdp_of_cdp _ _ (cdp_of_deep hm (hs v) (Full.Algebra.deep_anti (by omega) h))
  · intro h
    refine deep_le_of_sand hm (hs v) (cdp_of_bdp (δ := Z.δ) hc (c2 Z.b₁ Z.b₂ k) ?_)
    rwa [add_assoc]

/-! ## Strong approximation -/

/-- A level of depth at least `n` on `T`. -/
theorem exists_lev (Q : Full.Setup) (T : Finset (Full.Place Q.k)) (hT : ∀ v ∈ T, v ∉ Q.S)
    (n : ℕ) : ∃ l : Q.Lev, ∀ v ∈ T, n ≤ expo v l.1 := by
  obtain ⟨l, -, hl, -⟩ := Full.Group.exists_pow (Z := Q)
    ⟨⊤, top_ne_bot, fun v _ h => v.isPrime.ne_top (top_le_iff.1 h)⟩ T n hT
  exact ⟨l, fun v hv => by rw [hl v hv]; omega⟩

/-- Strong approximation in plane `k`, for arbitrary depths on `T`. -/
theorem pApprox (T : Finset Place) (g : ∀ v, Z.Gv v) (hg : ∀ v ∈ T, v ≠ Z.p → Fix k (mat (g v)))
    (n : Place → ℕ) :
    ∃ x : Z.G, Fix k (mat x) ∧ (∀ v ∈ T, Z.InK v (n v) ((g v)⁻¹ * Z.toLoc v x)) ∧
      ∀ v ∉ T, Z.InK v 0 (Z.toLoc v x) := by
  classical
  obtain ⟨m, hm, hcmp⟩ := exists_cmp Z k
  let B : Finset Place := (finite_dvd hm).toFinset
  let U : Finset Place := (T ∪ B).erase Z.p
  have hU : ∀ v ∈ U, v ≠ Z.p := fun v hv => Finset.ne_of_mem_erase hv
  let t : ∀ v, (pAlg Z k).Gv v := fun v =>
    if h : v ∈ T ∧ v ≠ Z.p then ((mem_range_pLoc (k := k) h.2 (g v)).2 (hg v h.1 h.2)).choose
    else 1
  let d : Place → ℕ := fun v => (if v ∈ T then n v else 0) + m.factorization v.prime
  obtain ⟨l, hl⟩ := exists_lev (pSetup Z k) U (fun v hv h => hU v hv (mem_pS.1 h)) (U.sup d)
  obtain ⟨u, hu1, hu2⟩ := (pBg Z k).approx (U.subtype fun v => v ∉ (pSetup Z k).S)
    (fun v => t v.1) l
  have key : ∀ v ∈ U, Z.InK v (if v ∈ T then n v else 0) ((pLoc Z k v (t v))⁻¹ *
      Z.toLoc v (pHom Z k u)) := by
    intro v hv
    have hv' : v ∉ (pSetup Z k).S := fun h => hU v hv (mem_pS.1 h)
    have := hu1 ⟨v, hv'⟩ (Finset.mem_subtype.2 hv)
    rw [toLoc_pHom, ← map_inv, ← map_mul]
    exact (hcmp v (hU v hv) _ _).1
      ((pBg Z k).grp.2.2.2.1.anti v _ _ _ ((Finset.le_sup (f := d) hv).trans (hl v hv)) this)
  refine ⟨pHom Z k u, (mem_range_pHom _).1 ⟨u, rfl⟩, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases hp : v = Z.p
    · subst hp; exact inK_at_p _ _
    have := key v (Finset.mem_erase.2 ⟨hp, Finset.mem_union_left _ hv⟩)
    have et : pLoc Z k v (t v) = g v := by
      simp only [t, dite_eq_left (And.intro hv hp)]
      exact ((mem_range_pLoc (k := k) hp (g v)).2 (hg v hv hp)).choose_spec
    rwa [et, ite_eq_left hv] at this
  · by_cases hp : v = Z.p
    · subst hp; exact inK_at_p _ _
    by_cases hB : v ∈ B
    · have := key v (Finset.mem_erase.2 ⟨hp, Finset.mem_union_right _ hB⟩)
      have et : t v = 1 := dite_eq_right fun h => hv h.1
      rwa [et, map_one, inv_one, one_mul, ite_eq_right hv] at this
    · have hv' : v ∉ (pSetup Z k).S := fun h => hp (mem_pS.1 h)
      have := hu2 ⟨v, hv'⟩ fun h => hB (by
        have := Finset.mem_of_mem_erase (Finset.mem_subtype.1 h)
        exact (Finset.mem_union.1 this).resolve_left hv)
      have h0 : m.factorization v.prime = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h => hB ((Set.Finite.mem_toFinset _).2 h)
      rw [toLoc_pHom]
      exact (hcmp v hp 0 _).1 (by rw [h0]; exact this)

end

end PlaneLib
