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

public import ThinPart.LieArith.CvWit
public import ThinPart.Shared.Gen.Frob
public import ThinPart.Shared.Tr.Main

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Powers of elements with rational adjoint image are products of rational exponentials -/

open Shared.Tr (Fund exists_transfer xg g0_ind)
open Shared.Gen (Frob nil_of)

/-- The exponent of the kernel of the adjoint action. -/
def zk (S : RSys) : ℕ := (S.C.det * S.C.det).toNat

theorem zk_pos (S : RSys) : 0 < zk S := by have := det_sq_pos S; unfold zk; omega

theorem pow_zk {G : Type} [CommGroup G] {S : RSys} {z : Fin S.r → G} (h : monoM S.C z = 1) :
    z ^ zk S = 1 := by
  have := congrArg (monoM (S.C.adjugate * (S.C.det • (1 : Matrix (Fin S.r) (Fin S.r) ℤ)))) h
  rw [monoM_monoM, mul_assoc, Matrix.smul_mul, one_mul, Matrix.mul_smul, adjugate_mul,
    smul_smul] at this
  funext i
  have e := congrFun this i
  change mono z _ = mono 1 _ at e
  rw [show ((S.C.det * S.C.det) • (1 : Matrix _ _ ℤ)) i =
    (S.C.det * S.C.det) • Pi.single i 1 from funext fun j => by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm], mono_smul, mono_single, mono_one,
    zpow_one] at e
  rw [Pi.pow_apply, ← zpow_natCast, zk, Int.toNat_of_nonneg (det_sq_pos _).le, e]; rfl

/-- The number of factors. -/
abbrev nf (S : RSys) : ℕ := 8 * S.r + 3

theorem exists_pad {α G : Type} [Zero α] [Monoid G] (f : α → G) (hf : f 0 = 1) {N : ℕ}
    {l : List α} (hl : l.length ≤ N) :
    ∃ a : Fin N → α, (∀ i, a i ∈ l ∨ a i = 0) ∧ (List.ofFn fun i => f (a i)).prod = (l.map f).prod := by
  refine ⟨fun i => l.getD i 0, fun i => ?_, ?_⟩
  · by_cases h : (i : ℕ) < l.length
    · exact .inl (by simp [h])
    · exact .inr (by simp [List.getD_eq_getElem?_getD, h])
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have : (List.ofFn fun i : Fin (l.length + k) => f (l.getD i 0)) =
        l.map f ++ List.replicate k 1 := List.ext_getElem (by simp) fun i _ _ => by
      by_cases h : i < l.length
      · simp [h, List.getElem_append_left]
      · simp [h, List.getElem_append_right, hf, Nat.le_of_not_lt h]
    rw [this]; simp

section Iso
variable {F : Type} [Field F] {D : ℕ}

/-- `C` is an isomorphism from `c` to `c'`. -/
def Iso (c c' : Bracket D F) (C : Mat D F) : Prop :=
  ∀ x y, C *ᵥ br c x y = br c' (C *ᵥ x) (C *ᵥ y)

theorem Iso.inv {c c' : Bracket D F} {C : (Mat D F)ˣ} (h : Iso c c' C) :
    Iso c' c ((C⁻¹ : (Mat D F)ˣ) : Mat D F) := fun x y => by
  conv_lhs => rw [← mv_mv_inv C x, ← mv_mv_inv C y, ← h, mv_inv_mv]

theorem Iso.mul {c c' c'' : Bracket D F} {C C' : Mat D F} (h : Iso c' c'' C) (h' : Iso c c' C') :
    Iso c c'' (C * C') := fun x y => by rw [← mulVec_mulVec, h', h, mulVec_mulVec, mulVec_mulVec]

theorem iso_of_single {c c' : Bracket D F} {C : Mat D F}
    (h : ∀ i j, C *ᵥ br c (Pi.single i 1) (Pi.single j 1) =
      br c' (C *ᵥ Pi.single i 1) (C *ᵥ Pi.single j 1)) : Iso c c' C :=
  LinearMap.congr_fun₂ (bilin_ext (B := (brL c).compr₂ (toLin' C))
    (B' := (brL c').compl₁₂ (toLin' C) (toLin' C)) h)

theorem Iso.map {F' : Type} [Field F'] (f : F →+* F') {c c' : Bracket D F} {C : Mat D F}
    (h : Iso c c' C) : Iso (c.map f) (c'.map f) (C.map f) := iso_of_single fun i j => by
  rw [← comp_single f i, ← comp_single f j, br_map, map_mv, map_mv, map_mv, br_map, h]

end Iso

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

theorem Coef.Ok.fund (hQ : Coef.Ok P Q M) : Fund P := fun j =>
  ⟨Q.hv j, fun e => by simpa [e] using hQ.one j, fun l => by
    change P.τ (P.H _) *ᵥ _ = _
    rw [(hQ.wv j).H]; simp [Pi.single_apply, eq_comm], fun i => hQ.up j _ (by simp)⟩

/-- The kernel of the adjoint action is central. -/
theorem commute_ker {z g : Pr X F} (hz : z ∈ P.Nrm) (h : z.2 = 1) (hg : g ∈ P.G0) :
    Commute z g := by
  refine (Subgroup.mem_centralizer_singleton_iff.1 (G0_le (K := Subgroup.centralizer {z})
    (fun i t => Subgroup.mem_centralizer_singleton_iff.2 ?_) hg)).symm
  have := conj_E ((nil_e (P := P) i).smul t) hz
  rw [show ac z (t • P.R.e i) = t • P.R.e i by rw [ac, h]; simp, mul_inv_eq_iff_eq_mul] at this
  exact this.symm

/-- Elements with the same adjoint image have the same `zk`-th power. -/
theorem Coef.Ok.pow_eq (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {g g' : Pr X F} (hg : g ∈ P.G0)
    (hg' : g' ∈ P.G0) (h : g'.2 = g.2) : g' ^ zk X.S = g ^ zk X.S := by
  have hz := mul_mem hg' (inv_mem hg)
  have h1 : (g' * g⁻¹).2 = 1 := by rw [Prod.snd_mul, Prod.snd_inv, h, mul_inv_cancel]
  have h2 : (g' * g⁻¹) ^ zk X.S = 1 := by
    obtain ⟨z, e⟩ := hQ.mem_T_of_ker hS hz h1
    rw [e, T_snd, ← map_one P.R.T] at h1
    rw [e, ← map_pow, pow_zk (P.R.T_injective h1), map_one]
  rw [← inv_mul_cancel_right g' g, (commute_ker (G0_le_Nrm hz) h1 hg).mul_pow, h2, one_mul]

theorem E_nsmul {x : Vec X.D F} (h : P.Nil x) (k : ℕ) : P.E ((k : F) • x) = P.E x ^ k :=
  Prod.ext (by rw [E, map_smul, ex_nsmul h]; rfl) (by rw [E, ad_smul, ex_nsmul h.ad]; rfl)



variable [IsAlgClosed F]

/-- A semilinear action on the adjoint representation lifts to the group. -/
theorem exists_lift (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (Γ : Gal P.adj) :
    ∃ ψ : P.G0 →* P.G0, (∀ g : P.G0, (ψ g : Pr X F).2 = (Γ.Θ (dd (g : Pr X F).2)).2) ∧
      ∀ (x : Vec X.D F) (hx : P.Nil x), (ψ ⟨P.E x, E_mem0 hx⟩ : Pr X F) = P.E (Γ.θ x) := by
  let ρ : Vec X.D F →ₗ[F] Mat X.n F :=
    { toFun := fun x => (P.τ (Γ.θ x)).map Γ.σ.symm
      map_add' := fun x y => by rw [map_add, map_add, Matrix.map_add _ (map_add _)]
      map_smul' := fun r x => by
        rw [Γ.θ_smul, map_smul]; ext; simp }
  have hρ : ∀ x, (ρ x).map Γ.σ.toRingHom = P.τ (Γ.θ x) := fun x => Matrix.ext fun i j =>
    Γ.σ.apply_symm_apply _
  have hinj : Function.Injective ρ := fun x y e =>
    Γ.θ_inj (P.inj (by rw [← hρ, ← hρ, e]))
  have hhom : ∀ x y, ρ (br P.c x y) = ρ x * ρ y - ρ y * ρ x := fun x y => by
    change (P.τ (Γ.θ (br P.adj.c x y))).map _ = _
    rw [Γ.θ_br, show P.τ (br P.adj.c (Γ.θ x) (Γ.θ y)) = _ from P.hom _ _,
      Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]; rfl
  obtain ⟨Φ, hΦ⟩ := exists_transfer hS hQ.fund ⟨hinj, hhom⟩
  let ψ0 : P.G0 →* Pr X F := ((mu Γ.σ.toRingHom).comp Φ).prod
    ((MonoidHom.snd _ _).comp (Γ.Θ.comp (dd.comp ((MonoidHom.snd _ _).comp P.G0.subtype))))
  have hx : ∀ i t, ψ0 (xg P i t) = P.E (Γ.θ (t • P.R.e i)) := fun i t => Prod.ext (Units.ext (by
    change ((Φ (xg P i t) : Mat X.n F)).map Γ.σ.toRingHom = _
    rw [hΦ.xr, ← nilExp_map, hρ, coe_E_fst (P := P) (nil_of_ad (Γ.nil_θ ((nil_e i).smul t).ad))]))
    (show (Γ.Θ (P.adj.E (t • P.R.e i))).2 = _ from
      congrArg Prod.snd (Γ.Θ_E (x := t • P.R.e i) ((nil_e i).smul t).ad))
  have hm : ∀ g, ψ0 g ∈ P.G0 := g0_ind P (by simp) (fun g h a b => by
    rw [map_mul]; exact mul_mem a b) fun i t => by
    rw [hx]; exact E_mem0 (nil_of_ad (Γ.nil_θ ((nil_e i).smul t).ad))
  refine ⟨ψ0.codRestrict _ hm, fun _ => rfl, fun x hx => ?_⟩
  have key : ∀ x (hx : P.Nil x), ψ0 ⟨P.E x, E_mem0 hx⟩ ^ zk X.S = P.E (Γ.θ x) ^ zk X.S :=
    fun x hx => hQ.pow_eq hS (E_mem0 (nil_of_ad (Γ.nil_θ hx.ad))) (hm _)
      (show (Γ.Θ (P.adj.E x)).2 = _ from congrArg Prod.snd (Γ.Θ_E hx.ad))
  have hk : (zk X.S : F) ≠ 0 := Nat.cast_ne_zero.2 (zk_pos _).ne'
  have h1 := hx.smul (zk X.S : F)⁻¹
  have e : (⟨P.E x, E_mem0 hx⟩ : P.G0) = ⟨P.E ((zk X.S : F)⁻¹ • x), E_mem0 h1⟩ ^ zk X.S :=
    Subtype.ext (by
      rw [SubgroupClass.coe_pow]
      change P.E x = P.E _ ^ _
      rw [← E_nsmul h1, smul_smul, mul_inv_cancel₀ hk, one_smul])
  change ψ0 _ = _
  rw [e, map_pow, key _ h1, ← E_nsmul (nil_of_ad (P := P) (Γ.nil_θ h1.ad)), Γ.θ_smul, smul_smul, map_inv₀,
    map_natCast, mul_inv_cancel₀ hk, one_smul]

/-- The semilinear action on the adjoint representation fixing a rational form. -/
def galOf {K : Type} [Field K] [CharZero K] (σ : F ≃+* F) (f : K →+* F)
    (hf : ∀ a, σ (f a) = f a) (B : SBr X.D K) (C : (Mat X.D F)ˣ)
    (hC : Iso (B.c.map f) P.c C) : Gal P.adj where
  σ := σ
  u := dd (C * (mu σ.toRingHom C)⁻¹)
  compat x := by
    have hb : (B.c.map f).map σ.toRingHom = B.c.map f := by
      funext i j l; exact hf _
    have h1 : Iso (B.c.map f) (P.c.map σ.toRingHom) (mu σ.toRingHom C : (Mat X.D F)ˣ) :=
      hb ▸ hC.map σ.toRingHom
    change ad P.c (_ *ᵥ _) = cju (C * (mu σ.toRingHom C)⁻¹) ((ad P.c x).map σ.toRingHom)
    rw [← ad_map]
    exact ((cju_eq_iff _).2 (mat_ext' fun y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec, ad_mulVec]
      exact (hC.mul h1.inv) _ _)).symm


/-- A lift of a semilinear action to the group. -/
structure Lft (Γ : Gal P.adj) (ψ : P.G0 →* P.G0) : Prop where
  snd : ∀ g : P.G0, (ψ g : Pr X F).2 = (Γ.Θ (dd (g : Pr X F).2)).2
  exp : ∀ (x : Vec X.D F) (hx : P.Nil x), (ψ ⟨P.E x, E_mem0 hx⟩ : Pr X F) = P.E (Γ.θ x)

theorem exists_lft (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (Γ : Gal P.adj) : ∃ ψ, Lft Γ ψ :=
  let ⟨ψ, a, b⟩ := exists_lift hQ hS Γ; ⟨ψ, a, b⟩

theorem Lft.unique {Γ : Gal P.adj} {ψ ψ' : P.G0 →* P.G0} (h : Lft Γ ψ) (h' : Lft Γ ψ') :
    ψ = ψ' := MonoidHom.ext <| g0_ind P (p := fun g => ψ g = ψ' g) (by simp)
  (fun g h a b => by rw [map_mul, map_mul, a, b]) fun i t => Subtype.ext
    ((h.exp _ ((nil_e i).smul t)).trans (h'.exp _ ((nil_e i).smul t)).symm)

/-- Undoing a twist in a lift. -/
theorem Lft.untw {Γ : Gal P.adj} {ψ : P.G0 →* P.G0} (w : P.G0) {v : Pr X.adj F}
    {hv : v ∈ P.adj.Nrm} (ev : dd (X := X) (w : Pr X F).2 = v) (h : Lft (Γ.tw v hv) ψ) :
    Lft Γ ((MulAut.conj w⁻¹).toMonoidHom.comp (ψ.comp (MulAut.conj w).toMonoidHom)) where
  snd g := by
    subst ev
    change w.1.2⁻¹ * (ψ (w * g * w⁻¹) : Pr X F).2 * w.1.2⁻¹⁻¹ = _
    rw [h.snd]
    change w.1.2⁻¹ * ((Γ.tw _ hv).Θ (dd (w.1.2 * g.1.2 * w.1.2⁻¹))).2 * w.1.2⁻¹⁻¹ = _
    rw [map_mul dd, map_mul dd, map_inv dd, Γ.tw_Θ]
    change w.1.2⁻¹ * (w.1.2 * (Γ.Θ (dd g.1.2)).2 * w.1.2⁻¹) * w.1.2⁻¹⁻¹ = _
    group
  exp x hx := by
    subst ev
    have hn := G0_le_Nrm w.2
    have hx' := hx.ac hn
    have hx'' : P.Nil (Γ.θ x) := nil_of_ad (Γ.nil_θ hx.ad)
    change w.1⁻¹ * (ψ ⟨w.1 * P.E x * w.1⁻¹, _⟩ : Pr X F) * w.1⁻¹⁻¹ = _
    simp only [conj_E hx hn]
    rw [h.exp _ hx', show (Γ.tw _ hv).θ (ac (X := X) w.1 x) = ac (X := X) w.1 (Γ.θ x) from Γ.tw_θ hv x,
      ← conj_E hx'' hn]
    group

/-- If `g ^ e` is fixed by the lift of a Frobenius-type automorphism, then `g ^ e` is a product of a fixed number of exponentials of
nilpotent elements defined over that field. -/
theorem exists_fix' (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {K : Type} [Field K] [CharZero K]
    (hW : WeightModel.CW X.D K) (σ : F ≃+* F) (hF : Frob σ) (f : K →+* F)
    (hf : ∀ a, σ (f a) = f a) (hsurj : ∀ a, σ a = a → ∃ b, f b = a) (B : SBr X.D K)
    (C : (Mat X.D F)ˣ) (hC : Iso (B.c.map f) P.c C) {g : Pr X F} (hg : g ∈ P.G0)
    (a : Mat X.D K) (ha : (g.2 : Mat X.D F) = cju C (a.map f)) (e : ℕ)
    (he : ∀ ψ, Lft (galOf σ f hf B C hC) ψ → (ψ ⟨g, hg⟩ : Pr X F).2 = g.2 →
      ψ (⟨g, hg⟩ ^ e) = ⟨g, hg⟩ ^ e) :
    ∃ l : Fin (nf X.S) → Vec X.D K, (∀ i, IsNilpotent (ad B.c (l i)) ∧
      P.Nil ((C : Mat X.D F) *ᵥ (f ∘ l i))) ∧
      (List.ofFn fun i => nilExp (P.τ ((C : Mat X.D F) *ᵥ (f ∘ l i)))).prod =
        ((g.1 : Mat X.n F)) ^ e := by
  classical
  let Γ := galOf σ f hf B C hC
  have hθ : ∀ x, Γ.θ ((C : Mat X.D F) *ᵥ x) =
      (C : Mat X.D F) *ᵥ (σ.toRingHom ∘ x) := fun x => by
    change ((C * (mu σ.toRingHom C)⁻¹ : (Mat X.D F)ˣ) : Mat X.D F) *ᵥ
      (σ.toRingHom ∘ ((C : Mat X.D F) *ᵥ x)) = _
    rw [← map_mv, ← coe_mu, mv_mul, mv_inv_mv]
  let Φ : Γ.Form K :=
    { f := f, B := B, C := C
      br' := fun x y => (congrArg ((C : Mat X.D F) *ᵥ ·) (br_map f x y)).symm.trans (hC _ _)
      fix := fun x => by rw [hθ]; exact congrArg _ (funext fun i => hf _)
      surj := fun y hy => by
        rw [← mv_mv_inv C y] at hy ⊢
        rw [hθ] at hy
        choose x hx using fun i => hsurj _ (congrFun (ac_inj (dd (X := X) C) hy) i)
        exact ⟨x, congrArg _ (funext hx)⟩ }
  obtain ⟨v, hv, tr, hσ, htr, hs⟩ := Gal.exists_stable (P := P.adj) hS Φ hW
  obtain ⟨w, hw, ew⟩ := mem_A0.1 (mem_A0_of_adj (P := P) hv)
  have hn := G0_le_Nrm hv
  obtain ⟨ψ, L⟩ := exists_lft hQ hS (Γ.tw v hn)
  have hψE := L.exp
  let G : Shared.Gen.Gal P :=
    { tr := tr
      φ := fun u => if h : u ∈ P.G0 then ψ ⟨u, h⟩ else 1
      mul := fun u hu u' hu' => by
        rw [dif_pos hu, dif_pos hu', dif_pos (mul_mem hu hu')]
        exact congrArg Subtype.val (map_mul ψ ⟨u, hu⟩ ⟨u', hu'⟩)
      exp := fun x hx => by
        rw [dif_pos (E_mem0 (nil_of hx)), htr]; exact hψE x (nil_of hx)
      simple := hs }
  have hfix : Γ.Θ (dd g.2) = dd g.2 := by
    rw [Gal.Θ_apply]
    change dd (C * (mu σ.toRingHom C)⁻¹) * dd (mu σ.toRingHom g.2) *
      (dd (C * (mu σ.toRingHom C)⁻¹))⁻¹ = _
    rw [← map_inv (dd (X := X)), ← map_mul (dd (X := X)), ← map_mul (dd (X := X))]
    refine congrArg _ (Units.ext ?_)
    change cju (C * (mu σ.toRingHom C)⁻¹) ((g.2 : Mat X.D F).map σ.toRingHom) = _
    rw [ha, map_cju, cju_mul_left, cju_inv_cju, Matrix.map_map,
      show (σ.toRingHom ∘ f : K → F) = f from funext hf]
  have hwn := G0_le_Nrm hw
  let u : P.G0 := ⟨w * g * w⁻¹, mul_mem (mul_mem hw hg) (inv_mem hw)⟩
  have ev : dd (X := X) w.2 = v := by
    rw [ew]
    obtain ⟨b, rfl⟩ := G0_le (K := (dd (X := X)).range) (fun i t => ⟨_, rfl⟩) hv
    rfl
  have L' := L.untw ⟨w, hw⟩ ev
  have hfx : ψ (u ^ e) = u ^ e := by
    have := he _ L' (by rw [L'.snd, hfix]; rfl)
    have := congrArg (MulAut.conj (⟨w, hw⟩ : P.G0)) this
    change MulAut.conj _ (MulAut.conj (⟨w, hw⟩ : P.G0)⁻¹ (ψ (MulAut.conj _ (⟨g, hg⟩ ^ e)))) = _ at this
    rw [map_pow, show MulAut.conj (⟨w, hw⟩ : P.G0) ⟨g, hg⟩ = u from rfl] at this
    rw [map_pow]; simpa [mul_assoc] using this
  obtain ⟨l, hl, hG, e⟩ := (G.cyc (by change Frob tr.σ; rw [hσ]; exact hF)).wd hQ hS
    (g := (u : Pr X F) ^ e) (pow_mem u.2 _) (by
      change (if h : _ then _ else _) = _
      rw [dif_pos (pow_mem u.2 _)]
      exact congrArg Subtype.val hfx)
  have hG' : ∀ x ∈ l, P.Nil x ∧ ∃ y, Φ.ι y = ac w⁻¹ x := fun x hx => by
    refine ⟨nil_of (hG x hx).2, Φ.surj _ ?_⟩
    have h1 : (Γ.tw v hn).θ x = x := by rw [← htr]; exact (hG x hx).1
    have h2 : ∀ y, ac w⁻¹ y = ac v⁻¹ y := fun y => by rw [ac, ac, Prod.snd_inv, Prod.snd_inv, ew]
    rw [h2]
    refine ac_inj v ?_
    rw [← Γ.tw_θ hn, ac_ac_inv, h1]
  choose! y hy using fun x hx => (hG' x hx).2
  have hE : ∀ x ∈ l, P.E (Φ.ι (y x)) = w⁻¹ * P.E x * w := fun x hx => by
    rw [hy x hx, ← conj_E (hG' x hx).1 (inv_mem hwn), inv_inv]
  obtain ⟨b, hb, eb⟩ := exists_pad (fun z => P.E (Φ.ι z)) (by simp [Φ.ι_zero, E_zero])
    (l := l.map y) (N := nf X.S) (by rwa [List.length_map])
  have hnil : ∀ i, P.Nil (Φ.ι (b i)) := fun i => by
    rcases hb i with h | h
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      rw [← e, hy x hx]; exact (hG' x hx).1.ac (inv_mem hwn)
    · rw [h, Φ.ι_zero, Nil, map_zero]; exact IsNilpotent.zero
  refine ⟨b, fun i => ⟨?_, hnil i⟩, ?_⟩
  · refine ⟨X.D, Matrix.map_injective f.injective (cju_inj C ?_)⟩
    change cju C ((ad B.c (b i) ^ X.D).map f) = cju C ((0 : Mat X.D K).map f)
    have e : cju C ((ad B.c (b i)).map f) = ad P.c (Φ.ι (b i)) := Φ.tr_ad _
    rw [show cju C ((ad B.c (b i) ^ X.D).map f) = cju C ((ad B.c (b i)).map f) ^ X.D from
      map_pow ((cjuHom C).toRingHom.comp (f.mapMatrix (m := Fin X.D))) _ _, e,
      pow_card_eq_zero (hnil i).ad, Matrix.map_zero _ (map_zero f), cju_zero]
  · rw [List.map_map, List.map_congr_left (g := MulAut.conj w⁻¹ ∘ P.E) fun x hx => by
      simp [hE x hx], ← List.map_map, ← map_list_prod, e, map_pow] at eb
    have := congrArg (fun u : Pr X F => (u.1 : Mat X.n F)) eb
    simp only [show ∀ L : List (Pr X F), (L.prod.1 : Mat X.n F) =
      (L.map fun u => (u.1 : Mat X.n F)).prod from fun L =>
        map_list_prod ((Units.coeHom _).comp (MonoidHom.fst _ _)) L, List.map_ofFn] at this
    rw [show (fun i => nilExp (P.τ ((C : Mat X.D F) *ᵥ (f ∘ b i)))) =
      (fun u : Pr X F => (u.1 : Mat X.n F)) ∘ fun i => P.E (Φ.ι (b i)) from
        funext fun i => (coe_E_fst (hnil i)).symm, this]
    simp [u, mul_assoc]

/-- **Rational exponentials.** If the adjoint image of `g` is defined over the fixed field of a
Frobenius-type automorphism, then `g ^ zk` is a product of a fixed number of exponentials of
nilpotent elements defined over that field. -/
theorem exists_fix (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {K : Type} [Field K] [CharZero K]
    (hW : WeightModel.CW X.D K) (σ : F ≃+* F) (hF : Frob σ) (f : K →+* F)
    (hf : ∀ a, σ (f a) = f a) (hsurj : ∀ a, σ a = a → ∃ b, f b = a) (B : SBr X.D K)
    (C : (Mat X.D F)ˣ) (hC : Iso (B.c.map f) P.c C) {g : Pr X F} (hg : g ∈ P.G0)
    (a : Mat X.D K) (ha : (g.2 : Mat X.D F) = cju C (a.map f)) :
    ∃ l : Fin (nf X.S) → Vec X.D K, (∀ i, IsNilpotent (ad B.c (l i)) ∧
      P.Nil ((C : Mat X.D F) *ᵥ (f ∘ l i))) ∧
      (List.ofFn fun i => nilExp (P.τ ((C : Mat X.D F) *ᵥ (f ∘ l i)))).prod =
        ((g.1 : Mat X.n F)) ^ zk X.S := by
  exact exists_fix' hQ hS hW σ hF f hf hsurj B C hC hg a ha _ fun ψ _ h => Subtype.ext (by
    rw [map_pow]; exact hQ.pow_eq hS hg (ψ _).2 h)

end Rep

end

end LieArith.Cv
