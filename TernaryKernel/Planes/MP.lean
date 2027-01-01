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
public import TernaryKernel.Core.KneserSpec
public import TernaryKernel.Planes.HIso
public import TernaryKernel.Planes.Approx

/-!
# No proper normal subgroup of finite index

`drop_places`: a subgroup of finite relative index in `G_V(n)` containing `G_{V ∪ W}(n)`
contains `G_V(n)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib TernaryKernel

noncomputable section

variable {Z : Setup}

variable (Z) in
/-- `G_V(n)` as a subgroup. -/
def Dsub (V : Finset Place) (n : ℕ) : Subgroup Z.G where
  carrier := {g | DeepOn Z V n g}
  one_mem' v _ := by rw [map_one]; exact (Ksub v Z n).one_mem
  mul_mem' ha hb v hv := by rw [map_mul]; exact (Ksub v Z n).mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact (Ksub v Z n).inv_mem (ha v hv)

theorem deep_anti {V : Finset Place} {m n : ℕ} {g : Z.G} (h : m ≤ n) (hg : DeepOn Z V n g) :
    DeepOn Z V m g := fun v hv => inK_anti h (hg v hv)

theorem deep_sub {V W : Finset Place} {n : ℕ} {g : Z.G} (h : V ⊆ W) (hg : DeepOn Z W n g) :
    DeepOn Z V n g := fun v hv => hg v (h hv)

/-- Approximation at one place, deep on `T`. -/
theorem exists_approx1 (hA : StrongApprox Z) {T : Finset Place} {v : Place} (hvT : v ∉ T)
    (a : Z.Gv v) (n : ℕ) : ∃ x : Z.G, a⁻¹ * Z.toLoc v x ∈ Ksub v Z n ∧ DeepOn Z T n x := by
  classical
  let U := insert v T
  let N := ∏ w ∈ U, w.prime ^ n
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (prime_prime w).ne_zero
  let s : ∀ w, Z.Gv w := Pi.mulSingle v a
  obtain ⟨x, hx, -⟩ := hA U s N hN
  have key : ∀ w ∈ U, (s w)⁻¹ * Z.toLoc w x ∈ Ksub w Z n := fun w hw =>
    inK_anti ((Nat.Prime.pow_dvd_iff_le_factorization (prime_prime w) hN).1
      (Finset.dvd_prod_of_mem (fun w : Place => w.prime ^ n) hw)) (hx w hw)
  refine ⟨x, ?_, fun w hw => ?_⟩
  · have := key v (Finset.mem_insert_self _ _)
    rwa [show s v = a from Pi.mulSingle_eq_same v _] at this
  · have hwv : w ≠ v := fun e => hvT (e ▸ hw)
    have := key w (Finset.mem_insert_of_mem hw)
    rwa [show s w = 1 from Pi.mulSingle_eq_of_ne hwv _, inv_one, one_mul] at this

/-- `M` has finite relative index in `A`. -/
def FinCov {G : Type} [Group G] (A M : Subgroup G) : Prop :=
  ∃ R : Finset G, (∀ r ∈ R, r ∈ A) ∧ ∀ x ∈ A, ∃ r ∈ R, r⁻¹ * x ∈ M

theorem FinCov.mono {G : Type} [Group G] {A B M : Subgroup G} (h : FinCov A M) (hBA : B ≤ A) :
    FinCov B M := by
  classical
  obtain ⟨R, -, hR⟩ := h
  let f : G → G := fun r => if h : ∃ y ∈ B, r⁻¹ * y ∈ M then h.choose else 1
  refine ⟨R.image f, fun r hr => ?_, fun x hx => ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [f]; split_ifs with h
    exacts [h.choose_spec.1, one_mem _]
  · obtain ⟨r, hr, hrx⟩ := hR x (hBA hx)
    have hex : ∃ y ∈ B, r⁻¹ * y ∈ M := ⟨x, hx, hrx⟩
    refine ⟨f r, Finset.mem_image_of_mem _ hr, ?_⟩
    simp only [f, dite_eq_left hex]
    have := mul_mem (inv_mem hex.choose_spec.2) hrx
    rwa [show (r⁻¹ * hex.choose)⁻¹ * (r⁻¹ * x) = hex.choose⁻¹ * x by group] at this

/-- Remove one place. -/
theorem drop_place (hA : StrongApprox Z) (hL : LocSimple Z) {T : Finset Place} {v : Place}
    (hvT : v ∉ T) {m n : ℕ} {M : Subgroup Z.G} (hcov : FinCov (Dsub Z T m) M)
    (hM : ∀ g, DeepOn Z T m g → Z.toLoc v g ∈ Ksub v Z n → g ∈ M) :
    ∀ g, DeepOn Z T m g → g ∈ M := by
  classical
  let B := Dsub Z T m
  let ι := Z.toLoc v
  let K := Ksub v Z n
  have app : ∀ (a : Z.Gv v) (l : ℕ), ∃ x ∈ B, a⁻¹ * ι x ∈ Ksub v Z (max l n) := fun a l => by
    obtain ⟨x, h1, h2⟩ := exists_approx1 hA hvT a (max (max l n) m)
    exact ⟨x, deep_anti (le_max_right _ _) h2, inK_anti (le_max_left _ _) h1⟩
  have wd : ∀ (a : Z.Gv v) (x y : Z.G), x ∈ B → y ∈ B → a⁻¹ * ι x ∈ K → a⁻¹ * ι y ∈ K →
      x ∈ M → y ∈ M := fun a x y hx hy h1 h2 hxM => by
    have := hM (x⁻¹ * y) (mul_mem (inv_mem hx) hy) (by
      have := mul_mem (inv_mem h1) h2
      rwa [show (a⁻¹ * ι x)⁻¹ * (a⁻¹ * ι y) = Z.toLoc v (x⁻¹ * y) by simp [ι]] at this)
    simpa using mul_mem hxM this
  let L : Subgroup (Z.Gv v) :=
    { carrier := {a | ∃ x ∈ B, a⁻¹ * ι x ∈ K ∧ x ∈ M}
      one_mem' := ⟨1, one_mem _, by simp, one_mem _⟩
      mul_mem' := by
        rintro a b ⟨x, hx, h1, hxM⟩ ⟨y, hy, h2, hyM⟩
        obtain ⟨l, hl⟩ := exists_conj_K b⁻¹ n
        obtain ⟨x', hx', h3⟩ := app a l
        have h4 := wd a x x' hx hx' h1 (inK_anti (le_max_right _ _) h3) hxM
        refine ⟨x' * y, mul_mem hx' hy, ?_, mul_mem h4 hyM⟩
        have := mul_mem (hl _ (inK_anti (le_max_left _ _) h3)) h2
        rwa [show b⁻¹ * (a⁻¹ * ι x') * b⁻¹⁻¹ * (b⁻¹ * ι y) = (a * b)⁻¹ * ι (x' * y) by
          rw [map_mul]; group] at this
      inv_mem' := by
        rintro a ⟨x, hx, h1, hxM⟩
        obtain ⟨l, hl⟩ := exists_conj_K a n
        obtain ⟨x', hx', h3⟩ := app a l
        have h4 := wd a x x' hx hx' h1 (inK_anti (le_max_right _ _) h3) hxM
        refine ⟨x'⁻¹, inv_mem hx', ?_, inv_mem h4⟩
        have := hl _ (inv_mem (inK_anti (le_max_left _ _) h3))
        rwa [show a * (a⁻¹ * ι x')⁻¹ * a⁻¹ = a⁻¹⁻¹ * ι x'⁻¹ by rw [map_inv]; group] at this }
  obtain ⟨R, hRB, hR⟩ := hcov
  have hfin : L.FiniteIndex := finiteIndex_of_cover L (R.image ι) fun a => by
    obtain ⟨x, hx, h1⟩ := app a 0
    obtain ⟨r, hr, hrx⟩ := hR x hx
    refine ⟨ι r, Finset.mem_image_of_mem _ hr, r⁻¹ * x, mul_mem (inv_mem (hRB r hr)) hx, ?_, hrx⟩
    rw [show ((ι r)⁻¹ * a)⁻¹ * ι (r⁻¹ * x) = a⁻¹ * ι x by rw [map_mul, map_inv]; group]
    exact inK_anti (le_max_right _ _) h1
  intro g hg
  obtain ⟨x, hx, h1, hxM⟩ : ∃ x ∈ B, (ι g)⁻¹ * ι x ∈ K ∧ x ∈ M :=
    (hL v L hfin ▸ Subgroup.mem_top _ : ι g ∈ L)
  exact wd _ x g hx hg h1 (by simp) hxM

/-- Remove finitely many places. -/
theorem drop_places (hA : StrongApprox Z) (hL : LocSimple Z) {V W : Finset Place} {n : ℕ}
    {M : Subgroup Z.G} (hcov : FinCov (Dsub Z V n) M)
    (hM : ∀ g, DeepOn Z V n g → DeepOn Z W n g → g ∈ M) : ∀ g, DeepOn Z V n g → g ∈ M := by
  classical
  induction W using Finset.induction_on with
  | empty => exact fun g hg => hM g hg fun _ h => absurd h (Finset.notMem_empty _)
  | insert v W hvW ih =>
    refine ih fun g hg hW => ?_
    have both : ∀ g, DeepOn Z (V ∪ W) n g → DeepOn Z V n g ∧ DeepOn Z W n g := fun g h =>
      ⟨deep_sub Finset.subset_union_left h, deep_sub Finset.subset_union_right h⟩
    have ins : ∀ g, DeepOn Z W n g → Z.InK v n (Z.toLoc v g) → DeepOn Z (insert v W) n g :=
      fun g h h' w hw => (Finset.mem_insert.1 hw).elim (fun e => e ▸ h') (h w)
    by_cases hv : v ∈ V
    · exact hM g hg (ins g hW (hg v hv))
    refine drop_place hA hL (T := V ∪ W) (v := v) (m := n) (n := n)
      (fun h => (Finset.mem_union.1 h).elim hv hvW)
      (hcov.mono fun g h => (both g h).1)
      (fun g h h' => hM g (both g h).1 (ins g (both g h).2 h')) g
      fun w hw => (Finset.mem_union.1 hw).elim (hg w) (hW w)

/-! ## Transfer to `H` -/

variable (Z) in
/-- The places where `D` ramifies. -/
def ramS : Finset Place := (Set.Finite.toFinset (hBg Z).ord.finite_ram : Finset Place)

theorem mem_ramS {v : Place} : v ∈ ramS Z ↔ (alg Z).Ram v := Set.Finite.mem_toFinset _

theorem deep_to_h {V : Finset Place} (hV : Z.p ∉ V) {n : ℕ} {u : (alg Z).G}
    (h : DeepOn Z V (n + shift Z) (hHom Z u)) : QInputs.DeepOn (hSetup Z) V n u :=
  fun v hv => inK_of_hLoc (v := v) (fun e => hV (e ▸ hv)) (by
    rw [← toLoc_hHom]; exact inK_anti (Nat.add_le_add_left (sh_le v) n) (h v hv))

theorem deep_of_h {V : Finset Place} {n : ℕ} {u : (alg Z).G}
    (h : QInputs.DeepOn (hSetup Z) V (n + shift Z) u) : DeepOn Z V n (hHom Z u) :=
  fun v hv => by
    by_cases hp : v = Z.p
    · subst hp; exact inK_at_p _ _
    · rw [toLoc_hHom]
      exact inK_hLoc hp ((hBg Z).grp.2.2.2.1.anti v _ _ _
        (Nat.add_le_add_left (sh_le v) n) (h v hv))

theorem not_mem_ramS : Z.p ∉ ramS Z := fun h => not_ram_of_spl Z.splits (mem_ramS.1 h)

/-- **Margulis–Platonov finiteness**, assuming Kneser's core. -/
theorem mp_of (hK : KneserCore) : Contract.MP := by
  classical
  intro Z hO hA hL N hN hfin
  obtain ⟨V₀, m₀, hcore⟩ := hK Z hO hA
  let W : Set Place := {v | ¬ (alg Z).Ram v}
  let f : (hSetup Z).GammaW W →* Z.G := (hHom Z).comp (Subgroup.subtype _)
  obtain ⟨l, hl⟩ := QLib.semiFull (hSetup Z) (hBg Z) (N.comap f) inferInstance inferInstance
  let d := (ramS Z).sup fun v => Full.expo v l.1
  obtain ⟨n, hn⟩ := hcore (V₀ ∪ ramS Z) Finset.subset_union_left m₀ le_rfl (d + shift Z) N
    (fun u _ x hx => hN.conj_mem x hx u) fun h hh hd => by
      obtain ⟨u, rfl⟩ := (mem_range_hHom h).2 hh
      have hd' := deep_to_h not_mem_ramS (deep_sub Finset.subset_union_right hd)
      let u' : (hSetup Z).GammaW W := ⟨u, QMetaplectic.Sem.mem_gammaW_ram (hBg Z).ord u⟩
      refine hl (x := u') (((hBg Z).grp.2.2.2.1.mem_congW W l u').2 fun v hv => ?_)
      have hr : v.1 ∈ ramS Z := mem_ramS.2 (not_not.1 hv)
      exact (hBg Z).grp.2.2.2.1.anti _ _ _ _
        (Finset.le_sup (f := fun v : Place => Full.expo v l.1) hr) (hd' _ hr)
  have hcov : FinCov (Dsub Z ∅ n) N := by
    have := Fintype.ofFinite (Z.G ⧸ N)
    exact ⟨Finset.univ.image (Quotient.out : Z.G ⧸ N → Z.G),
      fun _ _ _ h => absurd h (Finset.notMem_empty _), fun x _ =>
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (x : Z.G ⧸ N)),
          QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩
  exact eq_top_iff.2 fun g _ => drop_places hA hL hcov (fun g _ => hn g) g
    fun _ h => absurd h (Finset.notMem_empty _)

end

end PlaneLib
