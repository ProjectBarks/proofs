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

public import QuaternionKernel.Abelian2.Product
public import QuaternionKernel.Iface.Local

/-!
# Splitting `K(lev)` along `Qv` in the adelic group
-/

@[expose] public section

namespace QuaternionKernel.Abelian2

open Subgroup Ham.Abelian2 NumberField
open scoped Topology

noncomputable section

/-! ## Levels and places -/

section Places

variable {k : Type} [Field k] [NumberField k]

theorem expo_mono (v : Place k) {I J : Ideal (𝓞 k)} (hJ : J ≠ ⊥) (h : I ∣ J) :
    expo v I ≤ expo v J := by
  obtain ⟨L, rfl⟩ := h
  unfold expo
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (left_ne_zero_of_mul hJ)
    (right_ne_zero_of_mul hJ), Multiset.count_add]
  exact Nat.le_add_right _ _

theorem expo_pos (v : Place k) {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) (h : v.asIdeal ∣ I) :
    1 ≤ expo v I := by
  classical
  rw [Nat.one_le_iff_ne_zero, expo, ← Nat.pos_iff_ne_zero, Multiset.count_pos,
    Ideal.mem_normalizedFactors_iff hI]
  exact ⟨v.isPrime, Ideal.le_of_dvd h⟩

theorem prime_resChar (v : Place k) : (resChar v).Prime :=
  Nat.minFac_prime (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'

end Places

variable {Z : Setup}

theorem nonempty_splitLoc (hloc : LocalTheory Z) {B : Fixed Z} {v : Place Z.k}
    (hv : B.Adm v) : Nonempty (SplitLoc Z v) :=
  hloc.2 v (fun h => hv.1 (B.S_sub h)) (fun h => hv.1 (B.q₀_sub v (B.ram_sub v h)).1)
    fun h => hv.1 (B.small v (by
      rw [show (6 : 𝓞 Z.k) = 2 * 3 by norm_num]; exact v.asIdeal.mul_mem_right _ h))

/-- `K_v(n)` as a subgroup. -/
def Kloc (hc : CongApi Z) (v : Place Z.k) (n : ℕ) : Subgroup (Z.Gv v) :=
  (hc.subgroup v n).choose

theorem mem_Kloc (hc : CongApi Z) {v : Place Z.k} {n : ℕ} {g : Z.Gv v} :
    g ∈ Kloc hc v n ↔ Z.InK v n g := (hc.subgroup v n).choose_spec.1 g

theorem inK_one (v : Place Z.k) (n : ℕ) : Z.InK v n 1 := by
  simp [Setup.InK]

/-- Elements of `K_v(m)`, `m ≥ 1`, have a power of exponent prime to `l` in `K_v(n)`. -/
theorem exists_pow_local {v : Place Z.k} (P : SplitLoc Z v) {l : ℕ} (hl : l.Prime)
    (hlv : resChar v ≠ l) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {g : Z.Gv v} (hg : Z.InK v m g) :
    ∃ j : ℕ, j.Coprime l ∧ Z.InK v n (g ^ j) := by
  obtain ⟨a, ha⟩ := P.K_pow m n hm _ ((P.mem_K_iff m g).2 hg)
  refine ⟨_, ((Nat.coprime_primes (prime_resChar v) hl).2 hlv).pow_left a, ?_⟩
  rwa [← P.mem_K_iff, map_pow]

/-! ## The adelic group -/

variable (X : Completion Z)

open Classical in
/-- The components of `G(A_S)`. -/
def comps : Comps X.A fun v : Z.Out => Z.Gv v.1 where
  comp := X.comp
  ext := X.ext
  restrict Qv x := by
    obtain ⟨y, hy⟩ := (X.range fun v => if v ∈ Qv then X.comp v x else 1).2
      (Qv.finite_toSet.subset fun v hv => by
        by_contra h
        have h' : v ∉ Qv := h
        exact hv (by simp only [h', ↓reduceIte]; exact inK_one _ _))
    exact ⟨y, fun v hv => by simpa [hv] using hy v, fun v hv => by simpa [hv] using hy v⟩

/-- The embedding `Γ → Ghat`. -/
def emb : Z.Gamma →* X.E := X.ι.comp Z.Gamma.subtype

/-- The subgroup of `G(A_S)` cut out by `K_v(f v)`. -/
def Kf (hc : CongApi Z) (f : Place Z.k → ℕ) : Subgroup X.A where
  carrier := {x | ∀ v : Z.Out, Z.InK v.1 (f v.1) (X.comp v x)}
  one_mem' v := by rw [map_one]; exact inK_one _ _
  mul_mem' hx hy v := by
    rw [map_mul, ← mem_Kloc hc]
    exact mul_mem ((mem_Kloc hc).2 (hx v)) ((mem_Kloc hc).2 (hy v))
  inv_mem' hx v := by
    rw [map_inv, ← mem_Kloc hc]; exact inv_mem ((mem_Kloc hc).2 (hx v))

/-- `K`. -/
abbrev Ktop (hc : CongApi Z) : Subgroup X.A := Kf X hc fun _ => 0

/-- `K(M)`. -/
abbrev Klev (hc : CongApi Z) (M : Z.Lev) : Subgroup X.A := Kf X hc fun v => expo v M.1

open Classical in
/-- The places of `Qv` outside `S`. -/
def outSet (Qv : Finset (Place Z.k)) : Finset Z.Out := Qv.subtype (· ∉ Z.S)

variable {X} {hc : CongApi Z}

theorem mem_outSet {Qv : Finset (Place Z.k)} {v : Z.Out} : v ∈ outSet Qv ↔ v.1 ∈ Qv := by
  classical simp [outSet]

theorem isOpen_Kf {f : Place Z.k → ℕ} (M : Z.Lev) (hf : ∀ v, f v ≤ expo v M.1) :
    IsOpen (Kf X hc f : Set X.A) :=
  isOpen_of_mem_nhds _ ((X.basisA _).2 ⟨M, fun _ hx v => hc.anti v.1 _ _ _ (hf v.1) (hx v)⟩)

theorem isOpen_Klev (M : Z.Lev) : IsOpen (Klev X hc M : Set X.A) :=
  isOpen_Kf M fun _ => le_rfl

theorem norm_Klev (M : Z.Lev) : Normalizes (Ktop X hc) (Klev X hc M) := fun c hcK x hx v => by
  rw [map_mul, map_mul, map_inv, ← mem_Kloc hc]
  exact (hc.subgroup v.1 _).choose_spec.2 _ _ (hcK v) ((mem_Kloc hc).2 (hx v))

/-- The standing data for a completion. -/
theorem ext_of_api (api : X.Api) : Ext X.θ (emb X) (Ktop X hc) where
  cont := X.continuous_θ
  isOpenMap := X.isOpenMap_θ
  surj := X.surjective_θ
  compact := X.compact
  isOpen := (isOpen_Kf (X := X) (hc := hc) (f := fun _ => 0)
    ⟨⊤, top_ne_bot, fun v _ h => v.isPrime.ne_top (top_le_iff.1 h)⟩
    fun _ => Nat.zero_le _).preimage X.continuous_θ
  basis := X.basisE
  mem g := (api.mem_gamma g).1 g.2
  dense c hc' := api.dense (show X.θ c ∈ Ktop X hc from ker_le_comap (θ := X.θ) (Ktop X hc) hc')

theorem comap_Klev (api : X.Api) (M : Z.Lev) :
    ((Klev X hc M).comap X.θ).comap (emb X) = Z.cong M :=
  Subgroup.ext fun g => (api.mem_cong M g).symm

/-- `K(M)` splits along `Qv`. -/
theorem split_Klev {l : ℕ} (hl : l.Prime) {Qv : Finset (Place Z.k)}
    (hQ : ∀ v ∈ Qv, Nonempty (SplitLoc Z v)) (hlQ : ∀ v ∈ Qv, resChar v ≠ l) {M : Z.Lev}
    (hM : prodV Qv ∣ M.1) :
    Split l (Ktop X hc) (Klev X hc M) ((comps X).inner (Klev X hc M) (outSet Qv))
      ((comps X).outer (Klev X hc M) (outSet Qv)) :=
  (comps X).split _ (fun _ hx v => hc.anti v.1 _ _ _ (Nat.zero_le _) (hx v)) (isOpen_Klev M)
    (norm_Klev M)
    (fun x hx y hy v => by
      rcases hy v with h | h
      · change X.comp v y = X.comp v x at h
        rw [h]; exact hx v
      · change X.comp v y = 1 at h
        rw [h]; exact inK_one _ _)
    fun W hW h1 => by
      obtain ⟨N, hN⟩ := (X.basisA W).1 (hW.mem_nhds h1)
      let H : ∀ v : Z.Out, Subgroup (Z.Gv v.1) := fun v => Kloc hc v.1 (expo v.1 N.1)
      have e : (comps X).box H = Klev X hc N := Subgroup.ext fun x =>
        (comps X).mem_box.trans (forall_congr' fun _ => mem_Kloc hc)
      refine ⟨H, ?_, ?_, ?_, fun v hv x hx => ?_⟩
      · rw [e]; exact hN
      · rw [e]; exact isOpen_Klev N
      · rw [e]; exact norm_Klev N
      · have hv' := mem_outSet.1 hv
        obtain ⟨P⟩ := hQ _ hv'
        obtain ⟨j, hj, h⟩ := exists_pow_local P hl (hlQ _ hv')
          (expo_pos _ M.2.1 ((Finset.dvd_prod_of_mem _ hv').trans hM)) _ (hx v)
        exact ⟨j, hj, (mem_Kloc hc).2 h⟩

end

end QuaternionKernel.Abelian2
