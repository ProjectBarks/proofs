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

public import HomologyGrowth.ReductionTheory.Lat

@[expose] public section

/-!
# The uniform model over `ℚ`: data, group, good lattices and clamping
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open Matrix

noncomputable section

variable {n a b : ℕ}

/-! ### Dual lattices -/

theorem bil_add_l (J : MQ n) (x x' y : VQ n) : bil J (x + x') y = bil J x y + bil J x' y :=
  add_dotProduct _ _ _
theorem bil_add_r (J : MQ n) (x y y' : VQ n) : bil J x (y + y') = bil J x y + bil J x y' := by
  rw [bil, mulVec_add, dotProduct_add]; rfl

/-- The dual lattice `{x | J(L, x) ⊆ ℤ}`. -/
def dual (J : MQ n) (L : Lat n) : Lat n where
  carrier := {x | ∀ y ∈ L, IsI (bil J y x)}
  add_mem' ha hb y hy := by
    rw [bil, mulVec_add, dotProduct_add]; exact (ha y hy).add (hb y hy)
  zero_mem' _ _ := by rw [bil, mulVec_zero, dotProduct_zero]; exact isI_zero
  smul_mem' k _ ha y hy := by
    rw [bil, mulVec_smul, dotProduct_smul]; exact (ha y hy).zsmul k

theorem mem_dual {J : MQ n} {L : Lat n} {x : VQ n} :
    x ∈ dual J L ↔ ∀ y ∈ L, IsI (bil J y x) := Iff.rfl

theorem dual_anti {J : MQ n} {L L' : Lat n} (h : L ≤ L') : dual J L' ≤ dual J L :=
  fun _ hx y hy => hx y (h hy)

theorem dual_sup (J : MQ n) (L L' : Lat n) : dual J (L ⊔ L') = dual J L ⊓ dual J L' := by
  refine le_antisymm (le_inf (dual_anti le_sup_left) (dual_anti le_sup_right)) ?_
  rintro x ⟨h1, h2⟩ y hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
  rw [bil, add_dotProduct]; exact (h1 u hu).add (h2 v hv)

theorem le_dual_dual {J : MQ n} (hJ : Jᵀ = J) (L : Lat n) : L ≤ dual J (dual J L) :=
  fun x hx y hy => by rw [bil_comm hJ]; exact hy x hx

theorem dot_tmul' (P : MQ n) (x y : VQ n) : (Pᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ P *ᵥ y := by
  rw [mulVec_transpose, dotProduct_mulVec]

theorem mv_mem_im {g : GQ n} {L : Lat n} {x : VQ n} : gm g *ᵥ x ∈ im g L ↔ x ∈ L := by
  rw [mem_im, gi_gm_v]

/-- `x ∈ dual (P L0) ↔ Pᵀ J x ∈ L0`. -/
theorem mem_dual_im {J : MQ n} (hJ : Jᵀ = J) (P : GQ n) (x : VQ n) :
    x ∈ dual J (im P L0) ↔ (gm P)ᵀ *ᵥ J *ᵥ x ∈ L0 := by
  constructor
  · intro h
    refine mem_L0_of_dot fun y hy => ?_
    rw [dot_tmul', dotProduct_comm, ← bil]
    exact h _ (mv_mem_im.2 hy)
  · intro h y hy
    have hy' : gi P *ᵥ y ∈ L0 := hy
    have := isI_dot h hy'
    rwa [dot_tmul', gm_gi_v, dotProduct_comm] at this


/-- The dual basis matrix `J⁻¹ P⁻ᵀ`. -/
def dualB (J : GQ n) (P : GQ n) : GQ n :=
  mkG (gi J * (gi P)ᵀ) ((gm P)ᵀ * gm J) (by
    rw [mul_assoc, ← mul_assoc (gi P)ᵀ, ← transpose_mul, gm_gi, transpose_one, one_mul, gi_gm])

theorem dual_im (J : GQ n) (hJ : (gm J)ᵀ = gm J) (P : GQ n) :
    dual (gm J) (im P L0) = im (dualB J P) L0 := by
  ext x
  rw [mem_dual_im hJ, mem_im, show gi (dualB J P) = (gm P)ᵀ * gm J from rfl, mulVec_mulVec]

theorem dual_dual_im (J : GQ n) (hJ : (gm J)ᵀ = gm J) (P : GQ n) :
    dual (gm J) (dual (gm J) (im P L0)) = im P L0 := by
  refine le_antisymm (fun x hx => ?_) (le_dual_dual hJ _)
  rw [dual_im J hJ, mem_dual_im hJ, mulVec_mulVec] at hx
  have : (gm (dualB J P))ᵀ * gm J = gi P := by
    change (gi J * (gi P)ᵀ)ᵀ * gm J = _
    have : (gi J)ᵀ * gm J = 1 := by
      conv_lhs => rw [← hJ]
      rw [← transpose_mul, gm_gi, transpose_one]
    rw [transpose_mul, transpose_transpose, mul_assoc, this, mul_one]
  rwa [this] at hx

/-! ### Data -/

/-- The data of the uniform model. -/
structure Dat (n a b : ℕ) where
  J : GQ n
  symm : (gm J)ᵀ = gm J
  Jint : L0 ≤ dual (gm J) L0
  /-- The operators. -/
  c : Fin a → MQ n
  cint : ∀ j, ∀ x ∈ L0, c j *ᵥ x ∈ L0
  /-- The shift. -/
  s : GQ n
  sint : im s L0 ≤ L0
  sadj : (gm s)ᵀ * gm J = gm J * gm s
  scomm : ∀ j, gm s * c j = c j * gm s
  smem : ∃ j, c j = gm s

  /-- The fixed vectors. -/
  w : Fin b → VQ n
  wint : ∀ l, w l ∈ L0
  aniso : ∀ x : VQ n, x ≠ 0 → ∃ j, bil (gm J) x (c j *ᵥ x) ≠ 0
  /-- The index bound. -/
  m : ℤ
  m0 : m ≠ 0
  idx : ∀ x ∈ dual (gm J) L0, m • x ∈ L0

namespace Dat
variable (D : Dat n a b)

abbrev Jm : MQ n := gm D.J

/-- `x ↦ s^k x`. -/
def sh (k : ℕ) (x : VQ n) : VQ n := gm (D.s ^ k) *ᵥ x

theorem gm_pow (g : GQ n) (k : ℕ) : gm (g ^ k) = gm g ^ k := Units.val_pow_eq_pow_val g k

theorem sh_add (k l : ℕ) (x : VQ n) : D.sh (k + l) x = D.sh k (D.sh l x) := by
  rw [sh, sh, sh, pow_add, gm_mul, mulVec_mulVec]

@[simp] theorem sh_zero (x : VQ n) : D.sh 0 x = x := by simp [sh]

theorem sh_add' (k : ℕ) (x y : VQ n) : D.sh k (x + y) = D.sh k x + D.sh k y := mulVec_add _ _ _

theorem sh_smul (k : ℕ) (m : ℤ) (x : VQ n) : D.sh k (m • x) = m • D.sh k x := mulVec_smul _ _ _

theorem sh_surj (k : ℕ) (x : VQ n) : ∃ y, D.sh k y = x := ⟨_, gm_gi_v _ x⟩

theorem sh_c (k : ℕ) (j : Fin a) (x : VQ n) : D.sh k (D.c j *ᵥ x) = D.c j *ᵥ D.sh k x := by
  rw [sh, sh, mulVec_mulVec, mulVec_mulVec, gm_pow, (Commute.pow_left (D.scomm j) k).eq]

theorem sh_adj (k : ℕ) (x y : VQ n) : bil D.Jm (D.sh k x) y = bil D.Jm x (D.sh k y) := by
  have : (gm D.s ^ k)ᵀ * D.Jm = D.Jm * gm D.s ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, transpose_mul, mul_assoc, ih, ← mul_assoc, D.sadj, mul_assoc,
        ← pow_succ', pow_succ]
  have e := bil_mul' D.Jm (gm D.s ^ k) 1 x y
  rw [mul_one, one_mulVec, this] at e
  rw [sh, sh, gm_pow, ← e, bil, bil, mulVec_mulVec]

/-- `s^k L ⊆ L'`. -/
def Le (k : ℕ) (L L' : Lat n) : Prop := ∀ x ∈ L, D.sh k x ∈ L'

/-- `s L ⊆ L`. -/
def St (L : Lat n) : Prop := ∀ x ∈ L, D.sh 1 x ∈ L

variable {D}

theorem St.pow {L : Lat n} (h : D.St L) (k : ℕ) : D.Le k L L := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih => intro x hx; rw [sh_add]; exact ih _ (h x hx)

theorem Le.mono {k l : ℕ} {L L' : Lat n} (h : D.Le k L L') (hL : D.St L') (hkl : k ≤ l) :
    D.Le l L L' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkl
  intro x hx; rw [sh_add]; exact hL.pow d _ (h x hx)

theorem Le.trans {k l : ℕ} {L L' L'' : Lat n} (h : D.Le k L L') (h' : D.Le l L' L'') :
    D.Le (l + k) L L'' := fun x hx => by rw [sh_add]; exact h' _ (h x hx)

theorem Le.of_le {L L' : Lat n} (h : L ≤ L') : D.Le 0 L L' := fun x hx => by simpa using h hx

variable (D)

theorem st0 : D.St L0 := fun x hx => D.sint (by simpa [sh] using (mv_mem_im (g := D.s)).2 hx)

/-- `s^k L0`. -/
def up (k : ℕ) : Lat n := im (D.s ^ k) L0
/-- `s^(-k) L0`. -/
def dn (k : ℕ) : Lat n := im (D.s ^ k)⁻¹ L0

theorem mem_dn {k : ℕ} {x : VQ n} : x ∈ D.dn k ↔ D.sh k x ∈ L0 := Iff.rfl

theorem mem_up {k : ℕ} {x : VQ n} : x ∈ D.up k ↔ ∃ y ∈ L0, D.sh k y = x :=
  ⟨fun h => ⟨_, h, gm_gi_v _ x⟩, by rintro ⟨y, hy, rfl⟩; exact mv_mem_im.2 hy⟩

theorem sh_mem_up {k : ℕ} {x : VQ n} : D.sh k x ∈ D.up k ↔ x ∈ L0 := mv_mem_im

theorem le_up {k : ℕ} {L : Lat n} : D.up k ≤ L ↔ D.Le k L0 L :=
  ⟨fun h x hx => h (D.sh_mem_up.2 hx), fun h x hx => by
    obtain ⟨y, hy, rfl⟩ := D.mem_up.1 hx; exact h y hy⟩

theorem up_zero : D.up 0 = L0 := by simp [up]
theorem dn_zero : D.dn 0 = L0 := by simp [dn]

theorem up_anti {k l : ℕ} (h : k ≤ l) : D.up l ≤ D.up k := by
  rw [le_up]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx; rw [sh_add]; exact D.sh_mem_up.2 (D.st0.pow d x hx)

theorem dn_mono {k l : ℕ} (h : k ≤ l) : D.dn k ≤ D.dn l :=
  fun x hx => (show D.Le k (D.dn k) L0 from fun _ h => h).mono D.st0 h x hx

theorem up_le_dn (k l : ℕ) : D.up k ≤ D.dn l :=
  (D.up_anti (Nat.zero_le k)).trans (by rw [up_zero, ← dn_zero D]; exact D.dn_mono (Nat.zero_le l))

theorem st_up (k : ℕ) : D.St (D.up k) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := D.mem_up.1 hx
  rw [← sh_add, add_comm, sh_add]; exact D.sh_mem_up.2 (D.st0 y hy)

theorem st_dn (k : ℕ) : D.St (D.dn k) := fun x hx => by
  rw [mem_dn, ← sh_add, add_comm, sh_add]; exact D.st0 _ hx

theorem c_up (k : ℕ) (j : Fin a) {x : VQ n} (hx : x ∈ D.up k) : D.c j *ᵥ x ∈ D.up k := by
  obtain ⟨y, hy, rfl⟩ := D.mem_up.1 hx
  rw [← sh_c]; exact D.sh_mem_up.2 (D.cint j y hy)

theorem c_dn (k : ℕ) (j : Fin a) {x : VQ n} (hx : x ∈ D.dn k) : D.c j *ᵥ x ∈ D.dn k := by
  rw [mem_dn, sh_c]; exact D.cint j _ hx

theorem bil_up_dn {k : ℕ} {x y : VQ n} (hx : x ∈ D.up k) (hy : y ∈ D.dn k) :
    IsI (bil D.Jm x y) := by
  obtain ⟨z, hz, rfl⟩ := D.mem_up.1 hx
  rw [sh_adj]; exact D.Jint hy _ hz

/-! ### Good lattices -/

structure Good (L : Lat n) : Prop where
  comm : ∃ k, D.up k ≤ L ∧ L ≤ D.dn k
  int : L ≤ dual D.Jm L
  idx : ∀ x ∈ dual D.Jm L, D.m • x ∈ L
  stab : ∀ j, ∀ x ∈ L, D.c j *ᵥ x ∈ L
  st : D.St L
  wmem : ∀ l, D.w l ∈ L

theorem good0 : D.Good L0 :=
  ⟨⟨0, D.up_zero.le, D.dn_zero.ge⟩, D.Jint, D.idx, D.cint, D.st0, D.wint⟩

variable {D}

theorem Good.basis {L : Lat n} (h : D.Good L) : ∃ P : GQ n, im P L0 = L := by
  obtain ⟨k, h1, h2⟩ := h.comm; exact exists_basis _ _ h1 h2

theorem Good.bilI {L : Lat n} (h : D.Good L) {x y : VQ n} (hx : x ∈ L) (hy : y ∈ L) :
    IsI (bil D.Jm x y) := h.int hy x hx


variable (D)

theorem dual_dual {L : Lat n} {g h : GQ n} (h1 : im g L0 ≤ L) (h2 : L ≤ im h L0) :
    dual D.Jm (dual D.Jm L) = L := by
  obtain ⟨P, rfl⟩ := exists_basis _ _ h1 h2
  exact dual_dual_im D.J D.symm P

theorem dual_inf {L L' : Lat n} {g h : GQ n} (h1 : im g L0 ≤ L ⊓ L') (h2 : L ⊔ L' ≤ im h L0) :
    dual D.Jm (L ⊓ L') = dual D.Jm L ⊔ dual D.Jm L' := by
  have e : dual D.Jm (dual D.Jm L ⊔ dual D.Jm L') = L ⊓ L' := by
    rw [dual_sup, D.dual_dual (h1.trans inf_le_left) (le_sup_left.trans h2),
      D.dual_dual (h1.trans inf_le_right) (le_sup_right.trans h2)]
  rw [← e, D.dual_dual (g := dualB D.J h) (h := dualB D.J g)]
  · rw [← dual_im D.J D.symm]; exact le_sup_of_le_left (dual_anti (le_sup_left.trans h2))
  · rw [← dual_im D.J D.symm]
    exact sup_le (dual_anti (h1.trans inf_le_left)) (dual_anti (h1.trans inf_le_right))

/-- The clamped lattice. -/
def clamp (t : ℕ) (L : Lat n) : Lat n := (L ⊔ D.up t) ⊓ D.dn t

theorem up_le_clamp (t : ℕ) (L : Lat n) : D.up t ≤ D.clamp t L :=
  le_inf le_sup_right (D.up_le_dn t t)

theorem clamp_le_dn (t : ℕ) (L : Lat n) : D.clamp t L ≤ D.dn t := inf_le_right

theorem clamp_zero (L : Lat n) : D.clamp 0 L = L0 :=
  le_antisymm ((D.clamp_le_dn 0 L).trans D.dn_zero.le) (D.up_zero.ge.trans (D.up_le_clamp 0 L))

theorem idx_up {t : ℕ} {x : VQ n} (hx : x ∈ dual D.Jm (D.up t)) : D.m • x ∈ D.dn t := by
  rw [mem_dn, sh_smul]
  exact D.idx _ fun y hy => by rw [← sh_adj]; exact hx _ (D.sh_mem_up.2 hy)

theorem idx_dn {t : ℕ} {x : VQ n} (hx : x ∈ dual D.Jm (D.dn t)) : D.m • x ∈ D.up t := by
  obtain ⟨x, rfl⟩ := D.sh_surj t x
  rw [← sh_smul, sh_mem_up]
  refine D.idx _ fun y hy => ?_
  obtain ⟨y, rfl⟩ := D.sh_surj t y
  rw [sh_adj]; exact hx _ hy

variable {D}

theorem clamp_eq {t : ℕ} {L : Lat n} (h1 : D.up t ≤ L) (h2 : L ≤ D.dn t) : D.clamp t L = L := by
  rw [Dat.clamp, sup_eq_left.2 h1, inf_eq_left.2 h2]

theorem Good.good_clamp {L : Lat n} (h : D.Good L) (t : ℕ) : D.Good (D.clamp t L) := by
  obtain ⟨k, h1, h2⟩ := h.comm
  refine ⟨⟨t, D.up_le_clamp t L, D.clamp_le_dn t L⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hy'⟩ x ⟨hx, hx'⟩

    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.1 hy
    have e1 := D.bil_up_dn hv hy'
    have e2 := D.bil_up_dn hv' hx'
    have e3 := D.bil_up_dn hv (D.up_le_dn t t hv')
    rw [bil_comm D.symm] at e2
    have e4 := h.bilI hu hu'
    rw [bil_add_r] at e1
    rw [bil_add_l] at e2
    rw [bil_add_l, bil_add_r, bil_add_r]
    convert ((e4.add e1).add e2).sub e3 using 1; ring

  · intro x hx
    rw [Dat.clamp, D.dual_inf (g := D.s ^ t) (h := (D.s ^ (k + t))⁻¹) (D.up_le_clamp t L)
      (sup_le (sup_le (h2.trans (D.dn_mono (Nat.le_add_right k t))) (D.up_le_dn _ _))
        (D.dn_mono (Nat.le_add_left t k)))] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    rw [dual_sup] at hu
    rw [smul_add]
    exact add_mem ⟨Submodule.mem_sup_left (h.idx u hu.1), D.idx_up hu.2⟩
      (D.up_le_clamp t L (D.idx_dn hv))
  · rintro j x ⟨hx, hx'⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨?_, D.c_dn t j hx'⟩
    rw [mulVec_add]
    exact Submodule.add_mem_sup (h.stab j u hu) (D.c_up t j hv)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨?_, D.st_dn t _ hx'⟩
    rw [sh_add']
    exact Submodule.add_mem_sup (h.st u hu) (D.st_up t v hv)
  · intro l
    exact ⟨Submodule.mem_sup_left (h.wmem l), D.dn_mono (Nat.zero_le t) (D.dn_zero ▸ D.wint l)⟩

theorem le_sup_map {k : ℕ} {L L' M M' : Lat n} (h : D.Le k L M) (h' : D.Le k L' M') :
    D.Le k (L ⊔ L') (M ⊔ M') := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [sh_add']; exact Submodule.add_mem_sup (h u hu) (h' v hv)

theorem le_up_succ (t : ℕ) : D.Le 1 (D.up t) (D.up (t + 1)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := D.mem_up.1 hx
  rw [← sh_add, add_comm]; exact D.sh_mem_up.2 hy

theorem le_dn_succ (t : ℕ) : D.Le 1 (D.dn (t + 1)) (D.dn t) := fun x hx => by
  rw [mem_dn, ← sh_add]; exact hx

theorem Good.clamp_step {L : Lat n} (h : D.Good L) (t : ℕ) :
    D.Le 1 (D.clamp t L) (D.clamp (t + 1) L) ∧ D.Le 1 (D.clamp (t + 1) L) (D.clamp t L) :=
  ⟨fun x hx => ⟨le_sup_map (h.st.pow 1) (le_up_succ t) x hx.1,
      D.dn_mono (Nat.le_succ t) (D.st_dn t x hx.2)⟩,
    fun x hx => ⟨le_sup_map (h.st.pow 1)
      (fun y hy => D.up_anti (Nat.le_succ t) (D.st_up _ y hy)) x hx.1, le_dn_succ t x hx.2⟩⟩

theorem clamp_lip {r : ℕ} {L L' : Lat n} (h : D.Le r L L') (t : ℕ) :
    D.Le r (D.clamp t L) (D.clamp t L') := fun x hx =>
  ⟨le_sup_map h ((D.st_up t).pow r) x hx.1, (D.st_dn t).pow r x hx.2⟩

/-! ### The group -/

variable (D)

/-- The conditions defining the group, for one matrix. -/
structure Ok (g : MQ n) : Prop where
  isom : gᵀ * D.Jm * g = D.Jm
  comm : ∀ j, g * D.c j = D.c j * g
  scomm : g * gm D.s = gm D.s * g
  fix : ∀ l, g *ᵥ D.w l = D.w l
  den : ∃ k, ∀ x ∈ L0, D.sh k (g *ᵥ x) ∈ L0

variable {D}

theorem Ok.pres {g : MQ n} (h : D.Ok g) (x y : VQ n) : bil D.Jm (g *ᵥ x) (g *ᵥ y) = bil D.Jm x y := by
  rw [← bil_mul', h.isom]

theorem Ok.sh {g : MQ n} (h : D.Ok g) (k : ℕ) (x : VQ n) : g *ᵥ D.sh k x = D.sh k (g *ᵥ x) := by
  rw [Dat.sh, Dat.sh, mulVec_mulVec, mulVec_mulVec, gm_pow, (Commute.pow_right h.scomm k).eq]

theorem Ok.c {g : MQ n} (h : D.Ok g) (j : Fin a) (x : VQ n) :
    g *ᵥ D.c j *ᵥ x = D.c j *ᵥ g *ᵥ x := by
  rw [mulVec_mulVec, mulVec_mulVec, h.comm]

theorem Ok.mul {g g' : MQ n} (h : D.Ok g) (h' : D.Ok g') : D.Ok (g * g') where
  isom := by
    rw [transpose_mul, show g'ᵀ * gᵀ * D.Jm * (g * g') = g'ᵀ * (gᵀ * D.Jm * g) * g' by
      simp only [mul_assoc], h.isom, h'.isom]
  comm j := (Commute.mul_left (h.comm j) (h'.comm j)).eq
  scomm := (Commute.mul_left h.scomm h'.scomm).eq
  fix l := by rw [← mulVec_mulVec, h'.fix, h.fix]
  den := by
    obtain ⟨k, hk⟩ := h.den
    obtain ⟨l, hl⟩ := h'.den
    exact ⟨k + l, fun x hx => by rw [sh_add, ← mulVec_mulVec, ← h.sh]; exact hk _ (hl x hx)⟩

theorem ok_one : D.Ok 1 :=
  ⟨by simp, fun _ => by simp, by simp, fun _ => one_mulVec _, ⟨0, fun x hx => by simpa using hx⟩⟩

variable (D)

/-- The `S`-arithmetic group of the model. -/
def Δ : Subgroup (GQ n) where
  carrier := {g | D.Ok (gm g) ∧ D.Ok (gi g)}
  one_mem' := ⟨ok_one, ok_one⟩
  mul_mem' h h' := ⟨h.1.mul h'.1, h'.2.mul h.2⟩
  inv_mem' h := ⟨h.2, h.1⟩

variable {D}

theorem ok (g : D.Δ) : D.Ok (gm g.1) := g.2.1
theorem oki (g : D.Δ) : D.Ok (gi g.1) := g.2.2

theorem le_im (g : D.Δ) {k : ℕ} {L L' : Lat n} : D.Le k (im g.1 L) (im g.1 L') ↔ D.Le k L L' :=
  ⟨fun h x hx => by
    have := h _ (mv_mem_im.2 hx)
    rwa [← (ok g).sh, mv_mem_im] at this,
   fun h x hx => by rw [mem_im, (oki g).sh]; exact h _ hx⟩

theorem Ok.den' {g : MQ n} (h : D.Ok g) : ∃ k, ∀ l ≥ k, ∀ x ∈ L0, D.sh l (g *ᵥ x) ∈ L0 := by
  obtain ⟨k, hk⟩ := h.den
  refine ⟨k, fun l hl x hx => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [sh_add]; exact D.st0.pow d _ (hk x hx)

theorem Good.im {L : Lat n} (h : D.Good L) (g : D.Δ) : D.Good (im g.1 L) := by
  obtain ⟨k, h1, h2⟩ := h.comm
  obtain ⟨l, hl⟩ := (oki g).den'
  obtain ⟨l', hl'⟩ := (ok g).den'
  refine ⟨⟨k + (l + l'), ?_, ?_⟩, fun x hx y hy => ?_, fun x hx => ?_, fun j x hx => ?_,
    (le_im g).2 h.st, fun i => ?_⟩
  · rw [le_up]
    intro x hx
    rw [mem_im, (oki g).sh, sh_add]
    exact D.le_up.1 h1 _ (hl _ (Nat.le_add_right _ _) x hx)
  · intro x hx
    rw [mem_dn, add_comm, sh_add, ← gm_gi_v g.1 (D.sh k x), (oki g).sh]
    exact hl' _ (Nat.le_add_left _ _) _ (h2 hx)
  · rw [← (oki g).pres]; exact h.bilI hy hx
  · rw [mem_im, mulVec_smul]
    refine h.idx _ fun y hy => ?_
    rw [← (ok g).pres, gm_gi_v]; exact hx _ (mv_mem_im.2 hy)
  · rw [mem_im, (oki g).c]; exact h.stab j _ hx
  · rw [mem_im, (oki g).fix]; exact h.wmem i

end Dat

end

end ReductionTheory
