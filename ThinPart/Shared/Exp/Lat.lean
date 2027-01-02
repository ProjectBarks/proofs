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

public import ThinPart.Shared.Exp.Top
public import ThinPart.Shared.Iso

@[expose] public section

set_option linter.all false

/-!
# Lattices at primes

Localization of a module at a prime of `k`, the local-global principle, and the comparison of
a localized lattice with the standard lattice in coordinates, measured at primes of an
extension `L`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith Shared.Tor Shared.Torus NumberField

noncomputable section

section Loc
variable {k : Type} [Field k] [NumberField k] {V : Type} [AddCommGroup V] [Module k V]
  [Module (𝓞 k) V] [IsScalarTower (𝓞 k) k V]

theorem nmem_one (v : Pm k) : (1 : 𝓞 k) ∉ v.asIdeal :=
  (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top

theorem nmem_mul {v : Pm k} {a b : 𝓞 k} (ha : a ∉ v.asIdeal) (hb : b ∉ v.asIdeal) :
    a * b ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ha hb

/-- The localization of `M` at `v`. -/
def loc (M : Submodule (𝓞 k) V) (v : Pm k) : Submodule (𝓞 k) V where
  carrier := {x | ∃ d : 𝓞 k, d ∉ v.asIdeal ∧ d • x ∈ M}
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨a * b, nmem_mul ha hb, by
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact M.smul_mem _ h)
      (by rw [mul_smul]; exact M.smul_mem _ h')⟩
  zero_mem' := ⟨1, nmem_one v, by simp⟩
  smul_mem' r _ := fun ⟨a, ha, h⟩ => ⟨a, ha, by rw [smul_comm]; exact M.smul_mem _ h⟩

variable {M : Submodule (𝓞 k) V} {v : Pm k} {x : V}

theorem mem_loc_of_mem (h : x ∈ M) : x ∈ loc M v := ⟨1, nmem_one v, by rwa [one_smul]⟩

theorem loc_mono {M' : Submodule (𝓞 k) V} (h : M ≤ M') : loc M v ≤ loc M' v :=
  fun _ ⟨a, ha, h'⟩ => ⟨a, ha, h h'⟩

theorem smul_mem_loc {d : 𝓞 k} (hd : d ∉ v.asIdeal) : d • x ∈ loc M v ↔ x ∈ loc M v :=
  ⟨fun ⟨a, ha, h⟩ => ⟨a * d, nmem_mul ha hd, by rwa [mul_smul]⟩, (loc M v).smul_mem d⟩

theorem coe_smul' (d : 𝓞 k) (x : V) : (d : k) • x = d • x := algebraMap_smul k d x

theorem coe_smul_mem_loc {d : 𝓞 k} (hd : d ∉ v.asIdeal) : (d : k) • x ∈ loc M v ↔ x ∈ loc M v := by
  rw [coe_smul', smul_mem_loc hd]

/-- A scalar integral at `v` preserves the localization. -/
theorem smul_mem_loc' {r : k} (hr : Dp v 0 r) (h : x ∈ loc M v) : r • x ∈ loc M v := by
  obtain ⟨a, ⟨d, hd⟩, e⟩ := v.exists_primeCompl_mul_eq_of_integer r (dp_zero_iff.1 hr)
  rw [← coe_smul_mem_loc (d := d) hd, smul_smul, mul_comm,
    show r * (d : k) = a from e, coe_smul']
  exact (loc M v).smul_mem a h

/-- Linear maps preserve localizations. -/
theorem map_mem_loc {W : Type} [AddCommGroup W] [Module k W] [Module (𝓞 k) W]
    [IsScalarTower (𝓞 k) k W] {N : Submodule (𝓞 k) W} (f : V →ₗ[k] W)
    (hf : ∀ x ∈ M, f x ∈ loc N v) (h : x ∈ loc M v) : f x ∈ loc N v := by
  obtain ⟨d, hd, h⟩ := h
  rw [← smul_mem_loc hd, ← coe_smul', ← map_smul, coe_smul']
  exact hf _ h

/-- The local-global principle. -/
theorem mem_of_loc (h0 : ∃ n : ℕ, 0 < n ∧ (n : k) • x ∈ M) (h : ∀ v : Pm k, x ∈ loc M v) :
    x ∈ M := by
  let I : Ideal (𝓞 k) := M.comap (LinearMap.toSpanSingleton (𝓞 k) V x)
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨n, hn, hx⟩ := h0
    have hP0 : P ≠ ⊥ := fun e => by
      have : (n : 𝓞 k) ∈ I := by
        change (n : 𝓞 k) • x ∈ M
        rwa [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul k]
      have := hle this
      rw [e, Ideal.mem_bot] at this
      exact hn.ne' (by exact_mod_cast this)
    obtain ⟨d, hd, hx⟩ := h ⟨P, hP.isPrime, hP0⟩
    exact hd (hle hx)
  have : (1 : 𝓞 k) ∈ I := hI ▸ Submodule.mem_top
  change (1 : 𝓞 k) • x ∈ M at this
  rwa [one_smul] at this

/-- `v ^ j M` localized at `v`. -/
abbrev pw (M : Submodule (𝓞 k) V) (v : Pm k) (j : ℕ) : Submodule (𝓞 k) V :=
  loc ((v.asIdeal ^ j) • M) v

theorem pw_zero : pw M v 0 = loc M v := by rw [pw, pow_zero, Ideal.one_eq_top, Submodule.top_smul]

theorem smul_mem_pw {j : ℕ} {a : 𝓞 k} (ha : a ∈ v.asIdeal ^ j) (h : x ∈ loc M v) :
    a • x ∈ pw M v j :=
  let ⟨d, hd, h⟩ := h; ⟨d, hd, by rw [smul_comm]; exact Submodule.smul_mem_smul ha h⟩

theorem pw_le (j : ℕ) : pw M v j ≤ loc M v := loc_mono Submodule.smul_le_right

theorem rc_pow_mem (v : Pm k) (j : ℕ) : ((rc v : 𝓞 k) ^ j) ∈ v.asIdeal ^ j :=
  Ideal.pow_mem_pow ((nat_mem_iff _).2 dvd_rfl) j

theorem rc_smul_mem_pw (j : ℕ) (h : x ∈ loc M v) : ((rc v : k) ^ j) • x ∈ pw M v j := by
  have := smul_mem_pw (rc_pow_mem v j) h
  rwa [← coe_smul', show (((rc v : 𝓞 k) ^ j : 𝓞 k) : k) = (rc v : k) ^ j by simp] at this

/-- At an unramified prime `v M` is `p M`. -/
theorem inv_smul_of_pw (hv : (rc v : 𝓞 k) ∉ v.asIdeal ^ 2) (h : x ∈ pw M v 1) :
    (rc v : k)⁻¹ • x ∈ loc M v := by
  have ho : ord v (rc v : k) = 1 := le_antisymm (not_lt.1 fun h2 => hv (dp_coe_pow.1 (by
    simpa using (dp_self v (rc v : k)).mono (show ((2 : ℕ) : ℤ) ≤ _ by omega)))) (ord_rc_pos v)
  refine map_mem_loc ((rc v : k)⁻¹ • LinearMap.id) (fun y hy => ?_) h
  refine Submodule.smul_induction_on hy (fun a ha y hy => ?_) fun _ _ h1 h2 => by
    rw [map_add]; exact add_mem h1 h2
  change (rc v : k)⁻¹ • a • y ∈ _
  rw [← coe_smul' a, smul_smul]
  refine smul_mem_loc' ?_ (mem_loc_of_mem hy)
  rw [dp_mul_iff (inv_ne_zero (rc_ne v)), ord_inv (rc_ne v), ho]
  exact (dp_coe_pow.2 ha).mono (by omega)

end Loc

/-! ### Comparison with coordinates -/

section Cp
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {V : Type} [AddCommGroup V] [Module k V] [Module (𝓞 k) V] [IsScalarTower (𝓞 k) k V]
  {ι : Type} [Fintype ι]

/-- Depth of the coordinates. -/
def Dc (φ : V →ₗ[k] ι → k) (w : Pm L) (i : ℤ) (x : V) : Prop :=
  Dv w i (algebraMap k L ∘ φ x)

variable {φ : V →ₗ[k] ι → k} {w : Pm L} {i : ℤ} {x : V}

theorem dc_smul_iff {r : k} (hr : r ≠ 0) :
    Dc φ w i (r • x) ↔ Dc φ w (i - ord w (algebraMap k L r)) x := by
  rw [Dc, Dc, ← dv_smul_iff ((map_ne_zero _).2 hr)]
  exact iff_of_eq (congrArg _ (funext fun a => by simp))

theorem Dc.mono {j : ℤ} (h : Dc φ w i x) (hij : j ≤ i) : Dc φ w j x := Dv.mono h hij

theorem Dc.add {y : V} (h : Dc φ w i x) (h' : Dc φ w i y) : Dc φ w i (x + y) := fun a => by
  simpa using (h a).add (h' a)

theorem dc_zero : Dc φ w i (0 : V) := fun a => by simpa using dp_zero w i

theorem dc_unit {d : 𝓞 k} (hd : d ∉ (und k w).asIdeal) : Dc φ w i (d • x) ↔ Dc φ w i x := by
  rw [← coe_smul', dc_smul_iff (ne_zero_of_nmem hd), ord_alg_unit hd, sub_zero]

theorem dc_coe (d : 𝓞 k) (h : Dc φ w i x) : Dc φ w i (d • x) := fun a => by
  rw [← coe_smul', map_smul]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  exact ((dp_alg_zero w _).2 (dp_coe _ d)).mul' (h a) (by omega)

/-- `M` differs from the standard lattice by at most `q` in depth, and agrees with it at the
primes not dividing `B`. -/
structure Cp (M : Submodule (𝓞 k) V) (φ : V →ₗ[k] ι → k) (L : Type) [Field L] [NumberField L]
    [Algebra k L] (B q : ℕ) : Prop where
  pos : 0 < B
  den : ∀ x, ∃ n : ℕ, 0 < n ∧ (n : k) • x ∈ M
  le : ∀ (w : Pm L) x, x ∈ loc M (und k w) → Dc φ w (-q) x
  ge : ∀ (w : Pm L) x, Dc φ w q x → x ∈ loc M (und k w)
  good : ∀ (w : Pm L), ¬ rc w ∣ B → ∀ x, x ∈ loc M (und k w) ↔ Dc φ w 0 x

variable (L) in
theorem exists_cp {M : Submodule (𝓞 k) V} (hfg : M.FG)
    (hsp : Submodule.span k (M : Set V) = ⊤) (e : ι → V)
    (he : ∀ x, ∑ a, φ x a • e a = x) : ∃ B q, Cp M φ L B q := by
  classical
  have hden : ∀ x, ∃ n : ℕ, 0 < n ∧ (n : k) • x ∈ M := fun x =>
    exists_nat_smul_mem (hsp ▸ Submodule.mem_top)
  obtain ⟨t, rfl⟩ := hfg
  obtain ⟨d, hd, h1⟩ := exists_nat_common (univ : Finset ι)
    (P := fun n a => (n : k) • e a ∈ Submodule.span (𝓞 k) (t : Set V))
    (fun n m a => nat_smul_mem_mul _ m) fun a _ => hden _
  obtain ⟨d', hd', h2⟩ := exists_den_fintype fun p : t × ι => φ p.1 p.2
  set M := Submodule.span (𝓞 k) (t : Set V)
  have hle : ∀ (w : Pm L) x, x ∈ loc M (und k w) → Dc φ w (-ord w (d' : L)) x := by
    rintro w x ⟨c, hc, hx⟩
    rw [← dc_unit hc]
    generalize c • x = y at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact fun a => dp_of_den hd' (by
        simpa using (h2 (⟨y, hy⟩, a)).map (algebraMap k L).toIntAlgHom)
    | zero => exact dc_zero
    | add _ _ _ _ h h' => exact h.add h'
    | smul r _ _ h => exact dc_coe r h
  have hge : ∀ (w : Pm L) x, Dc φ w (ord w (d : L)) x → x ∈ loc M (und k w) := fun w x hx => by
    rw [← he x]
    refine sum_mem fun a _ => ?_
    have hd0 : (d : k) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    have := smul_mem_loc' (r := (d : k)⁻¹ * φ x a) ((dp_alg_zero w _).1 (by
      rw [map_mul, map_inv₀, map_natCast, dp_mul_iff (inv_ne_zero (Nat.cast_ne_zero.2 hd.ne')),
        ord_inv (Nat.cast_ne_zero.2 hd.ne')]
      exact (hx a).mono (by omega))) (mem_loc_of_mem (h1 a (mem_univ a)))
    rwa [smul_smul, mul_comm (d : k)⁻¹, inv_mul_cancel_right₀ hd0] at this
  obtain ⟨q, hq⟩ := exists_ord_le (L := L) hd
  obtain ⟨q', hq'⟩ := exists_ord_le (L := L) hd'
  refine ⟨d * d', q + q', Nat.mul_pos hd hd', hden, fun w x hx => (hle w x hx).mono ?_,
    fun w x hx => hge w x (hx.mono ?_), fun w hw x => ⟨fun hx => ?_, fun hx => hge w x ?_⟩⟩
  · have := hq' w; omega
  · have := hq w; omega
  · have := hle w x hx
    rwa [ord_nat_eq_zero fun h => hw (h.mul_left d), neg_zero] at this
  · rwa [ord_nat_eq_zero fun h => hw (h.mul_right d')]

end Cp

end

end Shared.Exp
