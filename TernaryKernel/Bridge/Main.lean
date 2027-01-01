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

public import TernaryKernel.Bridge.Real
public import TernaryKernel.Bridge.Exist

/-!
# From the congruence subgroup property of setups to the main statement
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel NumberField Abs
open CoreLib (QA Setup OrderApi StrongApprox LocSimple)
open scoped Matrix

noncomputable section

namespace Br

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K} {J : Mat K} {p : Place}
  {L : Submodule (𝓞 K) (Fin 3 → K)} {S : Finset Place} {M : Model σ J p}

theorem cspW_sys {Z : Setup} (hO : OrderApi Z) (hs : StrongApprox Z) (hl : LocSimple Z)
    (hc : Z.CSP) (S : Finset Place) : (sys Z hO).CSPW S :=
  Sys.cspW_of_csp (approx_sys hs) (csp_iff.2 hc) S fun v _ => hl v

/-! ## The adelic form -/

theorem Den.adelic (D : Den M L) (hO : OrderApi M.Z) (hs : StrongApprox M.Z)
    (hl : LocSimple M.Z) (hc : M.Z.CSP) (hp : M.Z.p ∈ S) :
    InducesArithmeticTopology σ J L S ∧
      Function.Surjective (theta σ J L S) ∧ kernel σ J L S = ⊥ := by
  let R := D.real hO hp
  refine ⟨(R.good (cpt M.Z hO)).mem_comap_iff, fun a => ?_, (Subgroup.eq_bot_iff_forall _).2
    fun x hx => Subtype.ext (R.eq_one (cpt M.Z hO) (cspW_sys hO hs hl hc S) x.2 hx)⟩
  obtain ⟨x, hx, e⟩ := R.exists_compl (cpt M.Z hO) (approx_sys hs) a
  exact ⟨⟨x, hx⟩, e⟩

/-! ## The finite-index form -/

theorem suppIn_pow (p : Place) (k : ℕ) : SuppIn {p} (p.prime ^ k) :=
  ⟨pow_ne_zero _ (prime_prime p).ne_zero, fun v hv => Finset.mem_singleton.2
    (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime p)).1
        ((prime_prime v).dvd_of_dvd_pow hv))))⟩

theorem Den.mi_of_cong (D : Den M L) {n : ℕ} (hn : n ≠ 0) {g : G σ J}
    (h : ∀ x, InLS L S x → ∃ y, InLS L S y ∧ (val g - 1) *ᵥ x = (n : ℤ) • y) :
    MI S (dv n (D.N • (mm (M.c.e g) - 1))) :=
  mi_of_mulVec fun j => by
    obtain ⟨y, hy, e⟩ := h _ (D.downS (S := S) (single_mem_std j))
    change (mm g - 1) *ᵥ _ = _ at e
    rw [← cv_sub_one M, map_nsmul, AddEquiv.apply_symm_apply, Matrix.mulVec_smul,
      natCast_zsmul] at e
    have e' := congrArg M.c.cv e
    rw [AddEquiv.apply_symm_apply, map_nsmul] at e'
    rw [dv_mulVec, Matrix.smul_mulVec, Den.N, mul_smul, e', smul_comm, dv_nsmul hn]
    exact D.upS hy

theorem Den.mi_of_cong' (D : Den M L) (m : Lev) {g : G σ J}
    (h : ∀ x, InLS L {p} x → ∃ y, InLS L {p} y ∧
      (val g - 1) *ᵥ x = ((ordCompl[p.prime] (m.1 * D.N) : ℕ) : ℤ) • y) :
    MI {p} (dv m.1 (mm (M.c.e g) - 1)) := by
  have ht : m.1 * D.N ≠ 0 := mul_ne_zero m.2 D.hN
  have h1 := D.mi_of_cong (Nat.ordCompl_pos p.prime ht).ne' h
  have e : dv m.1 (mm (M.c.e g) - 1) = dv (m.1 * D.N) (D.N • (mm (M.c.e g) - 1)) := by
    rw [dv_mul, dv_nsmul D.hN]
  rw [e, ← Nat.ordProj_mul_ordCompl_eq_self (m.1 * D.N) p.prime, dv_mul]
  have hs := suppIn_pow p ((m.1 * D.N).factorization p.prime)
  refine mi_of_mulVec fun j => std_of_suppIn hs ?_
  rw [dv_mulVec, nsmul_dv hs.1]
  exact h1.mulVec (single_mem_std j)

theorem Den.csp (D : Den M L) (hO : OrderApi M.Z) (hs : StrongApprox M.Z)
    (hl : LocSimple M.Z) (hc : M.Z.CSP) : CongruenceSubgroupProperty σ J L p := by
  intro H hH
  have hp : M.Z.p ∈ ({p} : Finset Place) := Finset.mem_singleton.2 M.hp
  obtain ⟨m, hm⟩ := (D.cmp hO hp).csp (cpt M.Z hO) (cspW_sys hO hs hl hc {p}) H hH
  have ht : m.1 * D.N ≠ 0 := mul_ne_zero m.2 D.hN
  refine ⟨_, Nat.ordCompl_pos p.prime ht, (Nat.coprime_ordCompl (prime_prime p) ht).symm,
    fun g hg => ?_⟩
  obtain ⟨y, hy, e⟩ := hm g ((mem_gamW_iff (hO := hO) hp m _).2 (D.mi_of_cong' m hg))
  rwa [← Subtype.ext e]

end Br

open Br in
/-- The main statement follows from the congruence subgroup property of setups. -/
theorem bridge : CoreLib.Contract.Bridge := by
  intro H
  refine ⟨exists_data, fun K _ _ hK => ⟨OrbitLib.exists_conj hK, exists_lattice,
    fun σ hσ J hJ L hL => ⟨?_, fun p hp => ?_⟩⟩⟩
  · rintro S ⟨p, hpS, hp⟩
    obtain ⟨M⟩ := nonempty_model hK hσ hJ hp
    obtain ⟨D⟩ := nonempty_den M hL
    obtain ⟨⟨hO, hs, -⟩, hl, hc⟩ := H M.Z
    exact D.adelic hO hs hl hc (M.hp.symm ▸ hpS)
  · obtain ⟨M⟩ := nonempty_model hK hσ hJ hp
    obtain ⟨D⟩ := nonempty_den M hL
    obtain ⟨⟨hO, hs, -⟩, hl, hc⟩ := H M.Z
    exact D.csp hO hs hl hc

end

end LayerLib
