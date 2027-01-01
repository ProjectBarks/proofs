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

public import QuaternionKernel.Lattice.Bridge
public import QuaternionKernel.Lattice.Ideal
public import QuaternionKernel.Lattice.Coarse
public import QuaternionKernel.Iface.Walk

/-!
# `Γ` as a lattice on `HArch × Tr₀`
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Lattice

open NumberField QuaternionKernel.Algebra

noncomputable section

variable {Z : Setup} (Tr : TreeSys Z)

/-! ### The distance -/

theorem tot_self (x : Tr.V) : Tr.tot x x = 0 := Finset.sum_eq_zero fun i _ => Tr.d_self i x

theorem d_le_tot (i : Z.Tv) (x y : Tr.V) : Tr.d i x y ≤ Tr.tot x y :=
  Finset.single_le_sum (f := fun i => Tr.d i x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- `Tr.dst` as a coarse distance. -/
def cdist : CDist Z.Gamma Tr.X where
  d := Tr.dst
  o := Tr.base
  self x := by simp [TreeSys.dst, tot_self]
  symm x y := by
    rw [TreeSys.dst, TreeSys.dst, dist_comm,
      show Tr.tot x.2 y.2 = Tr.tot y.2 x.2 from Finset.sum_congr rfl fun i _ => Tr.d_comm i _ _]
  trans x y z := by
    have h : Tr.tot x.2 z.2 ≤ Tr.tot x.2 y.2 + Tr.tot y.2 z.2 := by
      rw [TreeSys.tot, TreeSys.tot, TreeSys.tot, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Tr.d_tri i _ _ _
    have h' : (Tr.tot x.2 z.2 : ℝ) ≤ Tr.tot x.2 y.2 + Tr.tot y.2 z.2 := by exact_mod_cast h
    unfold TreeSys.dst
    linarith [dist_triangle x.1 y.1 z.1]
  smul g x y := by
    change dist ((g : Z.G) • x.1) ((g : Z.G) • y.1) + (Tr.tot (g • x.2) (g • y.2) : ℝ) = _
    rw [Hyperbolic.dist_smul_hArch,
      show Tr.tot (g • x.2) (g • y.2) = Tr.tot x.2 y.2 from
        Finset.sum_congr rfl fun i _ => Tr.d_smul i g _ _]
    rfl

/-! ### Properness -/

theorem proper (R : ℝ) : {g : Z.Gamma | Tr.dst Tr.base (g • Tr.base) ≤ R}.Finite := by
  obtain ⟨s, hs, H⟩ := Tr.den ⌈R⌉₊
  refine ((finite_of_dist_le Z.toAlg Z.isOrder (int_ne_zero hs.1) R).preimage
    Subtype.val_injective.injOn).subset fun g hg => ?_
  have h0 : (0 : ℝ) ≤ Tr.tot Tr.o (g • Tr.o) := Nat.cast_nonneg _
  have h1 : dist (hO Z.toAlg) ((g : Z.G) • hO Z.toAlg) + Tr.tot Tr.o (g • Tr.o) ≤ R := hg
  have h2 : (0 : ℝ) ≤ dist (hO Z.toAlg) ((g : Z.G) • hO Z.toAlg) := dist_nonneg
  refine ⟨?_, show dist (hO Z.toAlg) ((g : Z.G) • hO Z.toAlg) ≤ R by linarith⟩
  rw [← gsmul]
  refine H g fun i => (d_le_tot Tr i _ _).trans ?_
  exact_mod_cast (show (Tr.tot Tr.o (g • Tr.o) : ℝ) ≤ ⌈R⌉₊ by linarith [Nat.le_ceil R])

/-! ### Covering -/

theorem supp_compl_of_ordv {c : 𝓞 Z.k} (hc : (c : Z.k) ≠ 0)
    (h : ∀ v ∈ Z.S, ordv v (c : Z.k) = 0) : Supp (Z.S : Set (Place Z.k))ᶜ c := by
  refine ⟨Algebra.ne_zero_of_map hc, fun v hv hvS => ?_⟩
  have h0 : v.valuation Z.k (c : Z.k) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have h1 : v.valuation Z.k (c : Z.k) = 1 := by
    rw [← WithZero.exp_log h0, neg_eq_zero.1 (h v hvS), WithZero.exp_zero]
  exact ((norm_int_lt_iff v c).2 hv).ne ((norm_emb_eq_one_iff v _).2 h1)

variable {κ : ℕ} (hκ0 : κ ≠ 0)
  (hκ : ∀ x : Z.D, (∀ y ∈ Z.O, IsZ (ψ Z.a Z.b x y)) → (κ : Z.k) • x ∈ Z.O)

include hκ0 hκ in
/-- An admissible lattice inside the right ideal of a vertex. -/
theorem exists_adm (x : Tr.V) :
    ∃ X, (frameOf Z.isOrder Z.aniso Z.S hκ0).Adm X ∧ X ≤ Tr.lat x := by
  obtain ⟨e, he, he0, hev, H⟩ := Tr.lat_gen x
  have hn : nrd e ≠ 0 := fun h => he0 (Z.aniso e h)
  let c : 𝓞 Z.k := ⟨nrd e, Tr.lat_nrd x e he⟩
  have hc : Supp (Z.S : Set (Place Z.k))ᶜ c := supp_compl_of_ordv hn hev
  have heS : InOS Z.O Z.S e := Tr.lat_inS x e he
  have hle : gen Z.O Z.S e ≤ Tr.lat x := fun y hy' => by
    obtain ⟨hy, b, hb, hz⟩ := mem_gen.1 hy'
    refine H y hy b ⟨hb.1, fun v hv h => hb.2 v h hv⟩ _ hz ?_
    rw [mul_smul_comm, ← mul_assoc, mul_qinv hn, one_mul]
  exact ⟨_, ⟨fun y hy => ⟨(mem_gen.1 hy).1, inOS_star' Z.isOrder (mem_gen.1 hy).1⟩,
    comm_gen Z.isOrder heS rfl hc, fun y hy => Tr.lat_nrd x y (hle hy),
    dual_gen Z.isOrder heS rfl hc hκ⟩, hle⟩

include hκ0 hκ in
theorem cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Tr.X, ∃ g : Z.Gamma, Tr.dst (g • Tr.base) x ≤ C := by
  obtain ⟨R, ρ, hR, hρ, H⟩ := exists_cover_arch (A := Z.toAlg)
    (frameOf Z.isOrder Z.aniso Z.S hκ0)
  obtain ⟨N, hN, HN⟩ := exists_forall_finset R
    (fun r N => ∀ (g : Z.Gamma) x, (g : Z.G).val * r ∈ Tr.lat x → (Tr.tot (g • Tr.o) x : ℝ) ≤ N)
    (fun _ _ _ hle H g x h => (H g x h).trans hle) fun r hr => by
      obtain ⟨n, hn⟩ := Tr.lat_near r fun e => hR r hr (by rw [e, nrd_zero])
      refine ⟨(Fintype.card Z.Tv * n : ℕ), fun g x h => Nat.cast_le.2 ?_⟩
      simpa [TreeSys.tot] using Finset.sum_le_card_nsmul Finset.univ _ n fun i _ => hn g x h i
  refine ⟨ρ + N, add_nonneg hρ hN, fun x => ?_⟩
  obtain ⟨X, hX, hle⟩ := exists_adm Tr hκ0 hκ x.2
  obtain ⟨r, hr, γ, h1, h2⟩ := H x.1 X hX
  exact ⟨⟨γ.1, γ.2⟩, add_le_add h2 (HN r hr ⟨γ.1, γ.2⟩ x.2 (hle h1))⟩

include hκ0 hκ in
/-- Density of the orbit of the stabilizer of the base vertex. -/
theorem dense : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x : Hyperbolic.HArch Z.toAlg,
    ∃ g : Z.Gamma, g • Tr.o = Tr.o ∧ dist ((g : Z.G) • hO Z.toAlg) x ≤ ρ := by
  obtain ⟨R, ρ, -, hρ, H⟩ := exists_cover_arch (A := Z.toAlg)
    (frameOf Z.isOrder Z.aniso ∅ hκ0)
  refine ⟨ρ, hρ, fun x => ?_⟩
  obtain ⟨-, -, γ, -, h⟩ := H x _ ((frameOf Z.isOrder Z.aniso ∅ hκ0).adm_A (one_mul κ).symm hκ)
  have h1 : γ.1.val ∈ Z.O := mem_of_inOS_empty γ.2.1
  exact ⟨⟨γ.1, inOS_of_mem h1, inOS_of_mem (mem_of_inOS_empty γ.2.2)⟩, (Tr.fix_iff _).2 h1, h⟩

/-! ### Generation -/

theorem exists_chain (hH : HypApi Z.toAlg) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Tr.X, ∃ n, Chain Tr.dst c Tr.base n x := by
  obtain ⟨m, hm⟩ := Tr.chain
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨1 + m, by linarith, fun x => ?_⟩
  obtain ⟨n, h1⟩ := Chain.of_reflTransGen (d := fun a b => Tr.dst (a, Tr.o) (b, Tr.o))
    (c := 1 + m) (fun a b h => by
      change dist a b + (Tr.tot Tr.o Tr.o : ℝ) ≤ _
      rw [tot_self]; push_cast; linarith) (hH.chain (hO Z.toAlg) x.1)
  obtain ⟨n', h2⟩ := Chain.of_reflTransGen (d := fun a b => Tr.dst (x.1, a) (x.1, b))
    (c := 1 + m) (fun a b h => by
      change dist x.1 x.1 + ((∑ i, Tr.d i a b : ℕ) : ℝ) ≤ _
      have : ((∑ i, Tr.d i a b : ℕ) : ℝ) ≤ m := Nat.cast_le.2 h
      rw [dist_self]; linarith) (hm Tr.o x.2)
  exact ⟨_, (h1.map (d' := Tr.dst) (fun y => ((y, Tr.o) : Tr.X)) fun _ _ => id).append
    (h2.map (d' := Tr.dst) (fun y => ((x.1, y) : Tr.X)) fun _ _ => id)⟩

include hκ0 hκ in
theorem latApi (hH : HypApi Z.toAlg) : LatApi Tr := by
  obtain ⟨C, hC, hcov⟩ := cover Tr hκ0 hκ
  obtain ⟨c, hc, hch⟩ := exists_chain Tr hH
  obtain ⟨F, hF, -, -, htop⟩ := CDist.exists_gens (D := cdist Tr) hC hc hcov (proper Tr)
    fun g => hch _
  exact ⟨proper Tr, ⟨C, hC, hcov⟩, ⟨F, hF, htop⟩, dense Tr hκ0 hκ⟩

end

end QuaternionKernel.Lattice
