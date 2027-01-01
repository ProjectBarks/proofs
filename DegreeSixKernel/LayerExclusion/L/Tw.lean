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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Split
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Semidirect product with an involution -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

/-- An involutive automorphism. -/
class Inv2 (G : Type) [Group G] where
  c : G →* G
  c_c : ∀ g, c (c g) = g

/-- Apply `c` if `b`. -/
def ap {G : Type} [Group G] [Inv2 G] (b : Bool) (g : G) : G := if b then Inv2.c g else g

section
variable {G : Type} [Group G] [Inv2 G]

@[simp] theorem ap_false (g : G) : ap false g = g := rfl
@[simp] theorem ap_true (g : G) : ap true g = Inv2.c g := rfl
@[simp] theorem ap_one (b : Bool) : ap b (1 : G) = 1 := by cases b <;> simp
@[simp] theorem ap_mul (b : Bool) (g h : G) : ap b (g * h) = ap b g * ap b h := by
  cases b <;> simp
@[simp] theorem ap_inv (b : Bool) (g : G) : ap b g⁻¹ = (ap b g)⁻¹ := by cases b <;> simp
@[simp] theorem c_c (g : G) : Inv2.c (Inv2.c g) = g := Inv2.c_c g
theorem ap_xor (a b : Bool) (g : G) : ap (xor a b) g = ap a (ap b g) := by
  cases a <;> cases b <;> simp
@[simp] theorem ap_ap (a : Bool) (g : G) : ap a (ap a g) = g := by cases a <;> simp
end

/-- `G ⋊ ⟨c⟩`; the element `⟨g, b⟩` is `g c^b`. -/
@[ext] structure Tw (G : Type) where
  g : G
  b : Bool

namespace Tw

variable {G H : Type} [Group G] [Inv2 G] [Group H] [Inv2 H]

instance : Group (Tw G) where
  mul x y := ⟨x.g * ap x.b y.g, xor x.b y.b⟩
  one := ⟨1, false⟩
  inv x := ⟨ap x.b x.g⁻¹, x.b⟩
  mul_assoc x y z := Tw.ext (by change _ * _ * ap (xor _ _) _ = _ * ap _ (_ * _); rw [ap_xor]; simp [mul_assoc])
    (Bool.xor_assoc _ _ _)
  one_mul x := Tw.ext (one_mul _) (Bool.false_xor _)
  mul_one x := Tw.ext (by change _ * ap _ 1 = _; simp) (Bool.xor_false _)
  inv_mul_cancel x := Tw.ext (by change ap _ _ * ap _ _ = 1; simp) (Bool.xor_self _)

theorem mul_g (x y : Tw G) : (x * y).g = x.g * ap x.b y.g := rfl
theorem mul_b (x y : Tw G) : (x * y).b = xor x.b y.b := rfl
theorem inv_g (x : Tw G) : x⁻¹.g = ap x.b x.g⁻¹ := rfl
@[simp] theorem inv_b (x : Tw G) : x⁻¹.b = x.b := rfl
@[simp] theorem one_g : (1 : Tw G).g = 1 := rfl
@[simp] theorem one_b : (1 : Tw G).b = false := rfl

/-- The inclusion. -/
def inl : G →* Tw G where
  toFun g := ⟨g, false⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem inl_g (g : G) : (inl g).g = g := rfl
@[simp] theorem inl_b (g : G) : (inl g).b = false := rfl

theorem inl_inj : Function.Injective (inl : G → Tw G) := fun _ _ h => congrArg g h

@[simp] theorem inl_inj' {g h : G} : inl g = inl h ↔ g = h := inl_inj.eq_iff

/-- The involution. -/
def cc : Tw G := ⟨1, true⟩

@[simp] theorem cc_g : (cc : Tw G).g = 1 := rfl
@[simp] theorem cc_b : (cc : Tw G).b = true := rfl
@[simp] theorem cc_mul_cc : (cc : Tw G) * cc = 1 := Tw.ext (by simp [mul_g]) rfl
@[simp] theorem cc_inv : (cc : Tw G)⁻¹ = cc := inv_eq_of_mul_eq_one_right cc_mul_cc

theorem cm_cc (g : G) : cm (inl g) cc = inl (g * (Inv2.c g)⁻¹) := by
  rw [cm, cc_inv]; exact Tw.ext (by simp [mul_g, mul_b, inv_g]) rfl

theorem conj_cc (g : G) : cc * inl g * cc⁻¹ = inl (Inv2.c g) := by
  rw [cc_inv]; exact Tw.ext (by simp [mul_g]) rfl

theorem eq_inl_mul (x : Tw G) : x = inl x.g * if x.b then cc else 1 := by
  obtain ⟨g, _ | _⟩ := x <;> exact Tw.ext (by simp [mul_g]) rfl

/-- The induced map. -/
def map (f : G →* H) (hf : ∀ g, f (Inv2.c g) = Inv2.c (f g)) : Tw G →* Tw H where
  toFun x := ⟨f x.g, x.b⟩
  map_one' := Tw.ext (map_one f) rfl
  map_mul' x y := Tw.ext (by
    change f (x.g * ap x.b y.g) = f x.g * ap x.b (f y.g)
    cases x.b <;> simp [hf]) rfl

variable {f : G →* H} {hf : ∀ g, f (Inv2.c g) = Inv2.c (f g)}

@[simp] theorem map_g (x : Tw G) : (map f hf x).g = f x.g := rfl
@[simp] theorem map_b (x : Tw G) : (map f hf x).b = x.b := rfl
@[simp] theorem map_inl (g : G) : map f hf (inl g) = inl (f g) := rfl
@[simp] theorem map_cc : map f hf cc = cc := Tw.ext (map_one f) rfl

theorem map_surj (h : Function.Surjective f) : Function.Surjective (map f hf) := fun x => by
  obtain ⟨g, hg⟩ := h x.g
  exact ⟨⟨g, x.b⟩, Tw.ext hg rfl⟩

theorem mem_ker_map {x : Tw G} : x ∈ (map f hf).ker ↔ f x.g = 1 ∧ x.b = false := by
  rw [MonoidHom.mem_ker, Tw.ext_iff]; rfl

theorem ker_map : (map f hf).ker = f.ker.map inl := by
  ext ⟨g, b⟩
  rw [mem_ker_map]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨g, h, rfl⟩
  · rintro ⟨g, h, e⟩
    obtain ⟨rfl, rfl⟩ := Tw.mk.inj e
    exact ⟨h, rfl⟩

/-- The kernel of the induced map. -/
def kerEquiv : f.ker ≃* (map f hf).ker where
  toFun g := ⟨inl g, mem_ker_map.2 ⟨g.2, rfl⟩⟩
  invFun x := ⟨x.1.g, (mem_ker_map.1 x.2).1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Tw.ext rfl (mem_ker_map.1 x.2).2.symm)
  map_mul' _ _ := rfl

theorem inl_mem_map {S : Subgroup G} {g : G} : inl g ∈ S.map inl ↔ g ∈ S :=
  Subgroup.mem_map_iff_mem inl_inj

/-- `S ⋊ ⟨c⟩` for a `c`-stable subgroup `S`. -/
def sub (S : Subgroup G) (hS : ∀ g ∈ S, Inv2.c g ∈ S) : Subgroup (Tw G) :=
  have h : ∀ b, ∀ g ∈ S, ap b g ∈ S := fun b g hg => by cases b; exacts [hg, hS g hg]
  { carrier := {x | x.g ∈ S}
    one_mem' := one_mem S
    mul_mem' := fun {x y} hx hy => mul_mem hx (h _ _ hy)
    inv_mem' := fun {x} hx => h _ _ (inv_mem hx) }

theorem inl_mem_sub {S : Subgroup G} {hS : ∀ g ∈ S, Inv2.c g ∈ S} {g : G} :
    inl g ∈ sub S hS ↔ g ∈ S := Iff.rfl

/-! ### Topology -/

section Top
variable [TopologicalSpace G]

instance : TopologicalSpace (Tw G) := .induced (fun x => (x.g, x.b)) inferInstance

theorem continuous_pair : Continuous fun x : Tw G => (x.g, x.b) := continuous_induced_dom
theorem continuous_g : Continuous (g : Tw G → G) := continuous_pair.fst
theorem continuous_b : Continuous (b : Tw G → Bool) := continuous_pair.snd

theorem continuous_mk {T : Type*} [TopologicalSpace T] {f : T → G} {h : T → Bool}
    (hf : Continuous f) (hh : Continuous h) : Continuous fun t => (⟨f t, h t⟩ : Tw G) :=
  continuous_induced_rng.2 (hf.prodMk hh)

theorem continuous_inl : Continuous (inl : G → Tw G) := continuous_mk continuous_id continuous_const

theorem isOpen_iff {U : Set (Tw G)} : IsOpen U ↔ ∀ b, IsOpen {g : G | ⟨g, b⟩ ∈ U} := by
  refine ⟨fun hU b => hU.preimage (continuous_mk continuous_id continuous_const), fun h => ?_⟩
  refine ⟨{p : G × Bool | ⟨p.1, p.2⟩ ∈ U}, ?_, rfl⟩
  rw [isOpen_prod_iff]
  intro g b hp
  exact ⟨_, {b}, h b, isOpen_discrete _, hp, rfl, fun p hp' => by
    obtain ⟨g', b'⟩ := p
    obtain ⟨h1, rfl⟩ := hp'
    exact h1⟩

theorem isOpenMap_inl : IsOpenMap (inl : G → Tw G) := fun U hU => isOpen_iff.2 fun b => by
  cases b
  · convert hU using 1; exact Set.ext fun g => inl_inj.mem_set_image
  · convert isOpen_empty using 1
    exact Set.eq_empty_of_forall_notMem fun g ⟨_, _, e⟩ => Bool.noConfusion (congrArg b e)

instance [T2Space G] : T2Space (Tw G) :=
  T2Space.of_injective_continuous (f := fun x : Tw G => (x.g, x.b))
    (fun x y h => Tw.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) continuous_induced_dom

theorem isCompact_inl {S : Set G} (hS : IsCompact S) : IsCompact (inl '' S) :=
  hS.image continuous_inl

theorem basis (hb : ∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ U)
    (U : Set (Tw G)) (hU : U ∈ 𝓝 (1 : Tw G)) :
    ∃ H : Subgroup (Tw G), IsOpen (H : Set (Tw G)) ∧ (H : Set (Tw G)) ⊆ U := by
  obtain ⟨H, hH, h⟩ := hb _ (continuous_inl.continuousAt.preimage_mem_nhds hU)
  refine ⟨H.map inl, isOpenMap_inl _ hH, ?_⟩
  rintro _ ⟨g, hg, rfl⟩; exact h hg

theorem continuous_ap {T : Type*} [TopologicalSpace T] (hc : Continuous (Inv2.c : G → G))
    {f : T → G} {h : T → Bool} (hf : Continuous f) (hh : Continuous h) :
    Continuous fun t => ap (h t) (f t) := by
  have : (fun t => ap (h t) (f t)) = fun t => if h t = true then Inv2.c (f t) else f t := rfl
  rw [this]
  refine Continuous.if (p := fun t => h t = true) (fun t ht => ?_) (hc.comp hf) hf
  have hcl : IsClopen {t | h t = true} := (isClopen_discrete {true}).preimage hh
  rw [hcl.frontier_eq] at ht; exact ht.elim

theorem isTop [IsTopologicalGroup G] (hc : Continuous (Inv2.c : G → G)) :
    IsTopologicalGroup (Tw G) where
  continuous_mul := continuous_mk
    ((continuous_g.comp continuous_fst).mul (continuous_ap hc (continuous_g.comp continuous_snd)
      (continuous_b.comp continuous_fst)))
    ((continuous_of_discreteTopology (f := fun p : Bool × Bool => xor p.1 p.2)).comp
      ((continuous_b.comp continuous_fst).prodMk (continuous_b.comp continuous_snd)))
  continuous_inv := continuous_mk (continuous_ap hc continuous_g.inv continuous_b) continuous_b

theorem continuous_map [TopologicalSpace H] (h : Continuous f) : Continuous (map f hf) :=
  continuous_mk (h.comp continuous_g) continuous_b

theorem isOpenMap_map [TopologicalSpace H] (h : IsOpenMap f) : IsOpenMap (map f hf) :=
  fun U hU => isOpen_iff.2 fun b => by
    convert h _ (isOpen_iff.1 hU b) using 1
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => by
      obtain ⟨rfl, rfl⟩ := Tw.mk.inj e
      exact ⟨x.g, hx, rfl⟩, fun ⟨g, hg, e⟩ => ⟨⟨g, b⟩, hg, Tw.ext e rfl⟩⟩

theorem continuous_kerEquiv : Continuous (kerEquiv (f := f) (hf := hf)) :=
  (continuous_inl.comp continuous_subtype_val).subtype_mk _

theorem continuous_kerEquiv_symm : Continuous (kerEquiv (f := f) (hf := hf)).symm :=
  (continuous_g.comp continuous_subtype_val).subtype_mk _

end Top
end Tw

end

end LayerExclusion.L
end
