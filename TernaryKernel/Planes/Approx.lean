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
public import TernaryKernel.Planes.Emb

/-!
# Strong approximation

The closure of `G(ℚ)` in `∏_{v ∈ T} G_v × ∏_{v ∉ T} K_v` is a group. At each `v ∈ T` it
contains the coordinate plane groups and the groups of all rational planes through `e₀`,
which generate `G_v`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib TernaryKernel
open Full.Local (Sm)
open scoped Matrix

noncomputable section

variable {Z : Setup}

theorem exists_conj_K {v : Place} (g : Z.Gv v) (n : ℕ) :
    ∃ l : ℕ, ∀ h, h ∈ Ksub v Z l → g * h * g⁻¹ ∈ Ksub v Z n := by
  obtain ⟨a, ha⟩ := exists_ldp (mat g)
  obtain ⟨b, hb⟩ := exists_ldp (mat g⁻¹)
  refine ⟨a + b + n, fun h hh => ?_⟩
  rw [mem_Ksub, mat_mul, mat_mul, show mat g * mat h * mat g⁻¹ - 1 =
    mat g * (mat h - 1) * mat g⁻¹ by rw [mul_sub, sub_mul, mul_one, mat_mul_inv]]
  exact ((ha.mul hh).mul hb).mono (by push_cast; omega)

theorem exists_conj_all (T : Finset Place) (g : ∀ v, Z.Gv v) (n : ℕ) :
    ∃ l : ℕ, n ≤ l ∧ ∀ v ∈ T, ∀ h, h ∈ Ksub v Z l → g v * h * (g v)⁻¹ ∈ Ksub v Z n := by
  choose l hl using fun v => exists_conj_K (g v) n
  exact ⟨max n (T.sup l), le_max_left _ _, fun v hv h hh =>
    hl v h (inK_anti ((Finset.le_sup (f := l) hv).trans (le_max_right _ _)) hh)⟩

variable (Z) in
/-- The closure of `G(ℚ)` in `∏_{v ∈ T} G_v × ∏_{v ∉ T} K_v`. -/
def Cl (T : Finset Place) : Subgroup (∀ v, Z.Gv v) where
  carrier := {g | ∀ n : ℕ, ∃ x : Z.G, (∀ v ∈ T, (g v)⁻¹ * Z.toLoc v x ∈ Ksub v Z n) ∧
    ∀ v ∉ T, Z.toLoc v x ∈ Ksub v Z 0}
  one_mem' n := ⟨1, fun v _ => by simp, fun v _ => by simp⟩
  mul_mem' {g h} hg hh n := by
    obtain ⟨l, hl, hc⟩ := exists_conj_all T (fun v => (h v)⁻¹) n
    obtain ⟨x, hx, hx'⟩ := hg l
    obtain ⟨y, hy, hy'⟩ := hh n
    refine ⟨x * y, fun v hv => ?_, fun v hv => by rw [map_mul]; exact mul_mem (hx' v hv) (hy' v hv)⟩
    have := mul_mem (hc v hv _ (hx v hv)) (hy v hv)
    convert this using 1
    simp only [Pi.mul_apply, map_mul]; group
  inv_mem' {g} hg n := by
    obtain ⟨l, hl, hc⟩ := exists_conj_all T g n
    obtain ⟨x, hx, hx'⟩ := hg l
    refine ⟨x⁻¹, fun v hv => ?_, fun v hv => by rw [map_inv]; exact inv_mem (hx' v hv)⟩
    have := hc v hv _ (inv_mem (hx v hv))
    convert this using 1
    simp only [Pi.inv_apply, map_inv]; group

open Classical in
/-- The elements of `G(ℚ_v)` in the closure. -/
def Clv (T : Finset Place) {v : Place} (hv : v ≠ Z.p) : Subgroup (Z.Gloc v) :=
  (Cl Z T).comap ((MonoidHom.mulSingle (fun w => Z.Gv w) v).comp (gvE hv).toMonoidHom)

theorem mem_Clv {T : Finset Place} {v : Place} (hv : v ≠ Z.p) (hvT : v ∈ T) (g : Z.Gloc v) :
    g ∈ Clv T hv ↔ ∀ n : ℕ, ∃ x : Z.G, Z.InK v n ((gvE hv g)⁻¹ * Z.toLoc v x) ∧
      (∀ w ∈ T, w ≠ v → Z.InK w n (Z.toLoc w x)) ∧ ∀ w ∉ T, Z.InK w 0 (Z.toLoc w x) := by
  classical
  refine forall_congr' fun n => exists_congr fun x => ?_
  let s : ∀ w, Z.Gv w := Pi.mulSingle v (gvE hv g)
  change ((∀ w ∈ T, (s w)⁻¹ * Z.toLoc w x ∈ Ksub w Z n) ∧ _) ↔ _
  have es : s v = gvE hv g := Pi.mulSingle_eq_same v _
  have eo : ∀ w, w ≠ v → s w = 1 := fun w h => Pi.mulSingle_eq_of_ne h _
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨?_, fun w hw hwv => ?_, h'⟩
    · have := h v hvT; rwa [es] at this
    · have := h w hw; rwa [eo w hwv, inv_one, one_mul] at this
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun w hw => ?_, h2⟩
    by_cases hwv : w = v
    · subst hwv; rwa [es]
    · rw [eo w hwv, inv_one, one_mul]; exact h1 w hw hwv

theorem hasPl_Clv {T : Finset Place} {v : Place} (hv : v ≠ Z.p) (hvT : v ∈ T) :
    HasPl (Clv T hv) := by
  classical
  intro k g hg
  refine (mem_Clv hv hvT g).2 fun n => ?_
  let s : ∀ w, Z.Gv w := Pi.mulSingle v (gvE hv g)
  have es : s v = gvE hv g := Pi.mulSingle_eq_same v _
  have eo : ∀ w, w ≠ v → s w = 1 := fun w h => Pi.mulSingle_eq_of_ne h _
  obtain ⟨x, -, h1, h2⟩ := pApprox (k := k) T s (fun w _ _ => by
    by_cases hwv : w = v
    · subst hwv; rw [es]; exact hg
    · rw [eo w hwv]; exact fun _ => rfl) fun _ => n
  refine ⟨x, es ▸ h1 v hvT, fun w hw hwv => ?_, h2⟩
  have := h1 w hw; rwa [eo w hwv, inv_one, one_mul] at this

/-! ## Rational vectors in a given square class -/

theorem exists_q_near {v : Place} {δ : ℕ} (x : QA (Kv v) δ) (k : ℤ) :
    ∃ y : QA ℚ δ, QDp k (mapQ (algebraMap ℚ (Kv v)) y - x) := by
  obtain ⟨p, hp⟩ := exists_rat_near x.re k
  obtain ⟨q, hq⟩ := exists_rat_near x.im k
  refine ⟨⟨p, q⟩, ?_⟩
  simp only [QDp, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, mapQ_re, mapQ_im, eq_ratCast]
  exact ⟨vdeep_swap.1 hp, vdeep_swap.1 hq⟩

theorem vdeep_nq_sub {v : Place} {δ : ℕ} {k m : ℤ} {x y : QA (Kv v) δ} (hkm : m ≤ k)
    (hx : QDp m x) (h : QDp k (y - x)) : VDeep v (k + m) (nq y - nq x) := by
  have h1 := Full.Embed.sm_sq_sub (F := Kv v) hkm hx.1 h.1
  have h2 := Full.Embed.sm_sq_sub (F := Kv v) hkm hx.2 h.2
  rw [show nq y - nq x = (y.re ^ 2 - x.re ^ 2) + δ * (y.im ^ 2 - x.im ^ 2) by unfold nq; ring]
  exact VDeep.add h1 (VDeep.mul0 (vdeep_natCast δ) h2)

theorem exists_pl {v : Place} {c : Kv v} (hc : c ≠ 0) :
    ∃ P : Pl Z, Nm (Kv v) Z.δ (c * nP Z.b₁ Z.b₂ (Z.loc v P.a) (Z.loc v P.b)) := by
  obtain ⟨x, y, hxy⟩ := exists_bin (F := Kv v) (cast_ne Z.pos.1) (cast_ne Z.pos.2.1)
    (cast_ne Z.pos.2.2) c
  obtain ⟨e, he⟩ := exists_vdeep_all (![x.re, x.im, y.re, y.im] : Fin 4 → Kv v)
  let k : ℤ := max 0 (Full.Embed.dpt c) + e
  have hk : -(e : ℤ) ≤ k := by have := le_max_left 0 (Full.Embed.dpt c); omega
  obtain ⟨a, ha⟩ := exists_q_near x k
  obtain ⟨b, hb⟩ := exists_q_near y k
  have h1 := vdeep_nq_sub hk ⟨he 0, he 1⟩ ha
  have h2 := vdeep_nq_sub hk ⟨he 2, he 3⟩ hb
  have hd : Sm (Full.Embed.dpt c) (nP Z.b₁ Z.b₂ (Z.loc v a) (Z.loc v b) - c) := by
    rw [show nP Z.b₁ Z.b₂ (Z.loc v a) (Z.loc v b) - c =
      Z.b₁ * (nq (Z.loc v a) - nq x) + Z.b₂ * (nq (Z.loc v b) - nq y) by rw [← hxy, nP]; ring]
    exact VDeep.mono (VDeep.add (VDeep.mul0 (vdeep_natCast _) h1)
      (VDeep.mul0 (vdeep_natCast _) h2)) (by have := le_max_right 0 (Full.Embed.dpt c); omega)
  obtain ⟨h0, r, hr⟩ := Full.Embed.isSquare_mul_of_sm hc hd
  have h0' : nP Z.b₁ Z.b₂ a b ≠ 0 := fun h => h0 (by rw [Setup.loc, map_nP, h, map_zero])
  refine ⟨⟨a, b, nP_pos Z.pos.2.1 Z.pos.2.2 h0'⟩, ?_⟩
  change Nm _ _ (c * nP Z.b₁ Z.b₂ (Z.loc v a) (Z.loc v b))
  rw [hr, ← sq]; exact nm_sq r

theorem ne_zero_of_sq {F : Type} [Field F] [CharZero F] {δ : ℕ} (hδ : 0 < δ) {r : F}
    (hr : r * r = -(δ : F)) : r ≠ 0 := by
  rintro rfl
  exact cast_ne hδ (neg_eq_zero.1 (by rw [← hr, mul_zero]))

theorem Clv_eq_top {T : Finset Place} {v : Place} (hv : v ≠ Z.p) (hvT : v ∈ T) :
    Clv T hv = ⊤ := by
  by_cases hs : Z.Spl v
  · obtain ⟨r, hr⟩ := hs
    exact eq_top_of_split hr (ne_zero_of_sq Z.pos.1 hr) (cast_ne Z.pos.2.1)
      (cast_ne Z.pos.2.2) (hasPl_Clv hv hvT)
  · refine eq_top_of_hasE (hasPl_Clv hv hvT 0) fun c hc => ?_
    obtain ⟨P, hP⟩ := exists_pl (Z := Z) hc
    refine ⟨_, _, hasE_of (P.ne_loc v) (P.loc_a v) (P.loc_b v) fun u =>
      (mem_Clv hv hvT _).2 fun n => ?_, hP⟩
    have := P.approx T hvT u n
    rwa [P.loc_eq hv] at this

/-- **Strong approximation.** -/
theorem approx : Contract.Approx := by
  classical
  intro Z _ T g n _
  have key : ∀ U : Finset Place, U ⊆ T → (fun w => if w ∈ U then g w else 1) ∈ Cl Z T := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp only [Finset.notMem_empty, ite_false]; exact (Cl Z T).one_mem
    | insert v U hvU ih =>
      intro hU
      have h1 := ih ((Finset.subset_insert _ _).trans hU)
      have h2 : (Pi.mulSingle v (g v) : ∀ w, Z.Gv w) ∈ Cl Z T := by
        by_cases hp : v = Z.p
        · subst hp; rw [gv_p (g _), Pi.mulSingle_one]; exact (Cl Z T).one_mem
        · have : (gvE hp).symm (g v) ∈ Clv T hp := by
            rw [Clv_eq_top hp (hU (Finset.mem_insert_self _ _))]; trivial
          exact this
      convert mul_mem h2 h1 using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvU]
      · simp [hw]
  obtain ⟨x, h1, h2⟩ := key T subset_rfl n
  exact ⟨x, fun v hv => inK_anti (Nat.factorization_lt _ ‹n ≠ 0›).le
    (by have := h1 v hv; simp only [hv, ite_true] at this; exact this), h2⟩

end

end PlaneLib
