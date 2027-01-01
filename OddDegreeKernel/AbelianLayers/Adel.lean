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

public import OddDegreeKernel.AbelianLayers.Win
public import OddDegreeKernel.AbelianLayers.Layer
import all OddDegreeKernel.AbelianLayers.Win

/-! # Characters of the kernel over one place -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.AB

noncomputable section

open OddDegreeKernel Inputs NA Module Filter Topology

variable {Z : Setup}

/-- The completion as an abstract extension. -/
abbrev extOf (Cx : Ctx Z) : Ext where
  A := Cx.X.A
  E := Cx.X.E
  θ := Cx.X.θ
  surjective_θ := Cx.X.surjective_θ
  compact_C := Cx.api.compact_C
  basisE := Cx.X.basisE

instance (Cx : Ctx Z) : TopologicalSpace (extOf Cx).A := Cx.X.topA

/-- The space of characters. -/
abbrev Ch (Cx : Ctx Z) (l : ℕ) : Type := W (extOf Cx) l

/-- The action on characters. -/
abbrev ρA (Cx : Ctx Z) (l : ℕ) [Fact l.Prime] : Representation (ZMod l) Cx.X.A (Ch Cx l) :=
  repA (extOf Cx) l

variable {Cx : Ctx Z} (S : Site Cx)

theorem ext_site {x y : Cx.X.A} (h1 : S.cmp x = S.cmp y) (h2 : S.out x = S.out y) : x = y := by
  rw [← S.inc_cmp_mul_out x, ← S.inc_cmp_mul_out y, h1, h2]

theorem cmp_Uo {m : Lev} {c : Cx.X.A} (hc : c ∈ Cx.Uo S.v m) : S.cmp c = 1 := by
  change S.e _ = 1; rw [(Cx.mem_Uo.1 hc).2, map_one]

theorem out_Uo {m : Lev} {c : Cx.X.A} (hc : c ∈ Cx.Uo S.v m) : S.out c = c :=
  Cx.out_of_eq_one (Cx.mem_Uo.1 hc).2

/-- `K_v(m)` inside `G(𝔸_f)`. -/
def Vin (m : ℕ) : Subgroup Cx.X.A := (Cg Z S.v m).comap S.cmp ⊓ S.out.ker

variable {S}

theorem mem_Vin {m : ℕ} {x : Cx.X.A} : x ∈ Vin S m ↔ S.cmp x ∈ Cg Z S.v m ∧ S.out x = 1 := Iff.rfl

theorem inc_mem_Vin {m : ℕ} {g : G3 Z S.v} (hg : g ∈ Cg Z S.v m) : S.inc g ∈ Vin S m :=
  mem_Vin.2 ⟨by rwa [S.cmp_inc], S.out_inc g⟩

theorem eq_inc_of_Vin {m : ℕ} {x : Cx.X.A} (hx : x ∈ Vin S m) : S.inc (S.cmp x) = x := by
  conv_rhs => rw [← S.inc_cmp_mul_out x]
  rw [hx.2, mul_one]

theorem conj_mem_Vin {m : ℕ} {k h : Cx.X.A} (hk : k ∈ Cx.K1) (hh : h ∈ Vin S m) :
    k * h * k⁻¹ ∈ Vin S m := by
  rw [mem_Vin, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hh.2]
  exact ⟨conj_mem_Cg (S.cmp_mem hk) hh.1, by simp⟩

theorem Vin_le_Vk {m : ℕ} {n : Lev} : Vin S m ≤ S.Vk m n := fun _ hx =>
  S.mem_Vk.2 ⟨(mem_Vin.1 hx).1, by rw [(mem_Vin.1 hx).2]; exact one_mem _⟩

theorem Uo_le_Vk {m : ℕ} {n : Lev} : Cx.Uo S.v n ≤ S.Vk m n := fun _ hx =>
  S.mem_Vk.2 ⟨by rw [cmp_Uo S hx]; exact one_mem _, by rw [out_Uo S hx]; exact hx.1⟩

theorem out_mem_Uo' {n : Lev} {x : Cx.X.A} (hx : S.out x ∈ Cx.K n) :
    S.out x ∈ Cx.Uo S.v n := ⟨hx, Cx.comp_out _ _⟩

theorem decomp_Vk {m : ℕ} {n : Lev} {x : Cx.X.A} (hx : x ∈ S.Vk m n) :
    (S.inc (S.cmp x))⁻¹ * x ∈ Cx.Uo S.v n := by
  have : (S.inc (S.cmp x))⁻¹ * x = S.out x := by
    rw [inv_mul_eq_iff_eq_mul, S.inc_cmp_mul_out]
  rw [this]; exact out_mem_Uo' hx.2

theorem Vk_anti {m m' : ℕ} {n n' : Lev} (hm : m ≤ m') (hn : n.1 ∣ n'.1) :
    S.Vk m' n' ≤ S.Vk m n := fun _ hx => ⟨Cg_anti hm hx.1, Cx.K_anti hn hx.2⟩

variable (S) in
/-- The splitting of `K_v(m) · (K(n) outside v)`. -/
def spl (m : ℕ) (hm : 1 ≤ m) (n : Lev) : Spl (extOf Cx) S.v.prime where
  K := Cx.K1
  V := S.Vk m n
  Vin := Vin S m
  Vout := Cx.Uo S.v n
  H := Vin S 1
  compact := Cx.isCompact_Δ
  isOpen := Cx.isOpen_Δ
  cont := Cx.X.continuous_θ
  openMap := Cx.X.isOpenMap_θ
  le_K := S.Vk_le m n
  isOpen_V := S.isOpen_Vk m n
  norm_V _ hk _ hh := S.conj_mem_Vk hk hh
  in_le := Vin_le_Vk
  out_le := Uo_le_Vk
  in_H _ hx := ⟨Cg_anti hm hx.1, hx.2⟩
  H_le := Vin_le_Vk.trans (S.Vk_le 1 n)
  norm_out _ hk _ hh := Cx.conj_mem_Uo (S.Vk_le m n hk) hh
  norm_in _ hk _ hh := conj_mem_Vin (S.Vk_le m n hk) hh
  norm_H _ hk _ hh := conj_mem_Vin hk hh
  comm a ha b hb := by
    rw [← eq_inc_of_Vin ha]; exact S.commute' (Cx.mem_Uo.1 hb).2
  comm_H h hh x hx := by
    have h1 : h ∈ Cx.K1 := Vin_le_Vk.trans (S.Vk_le 1 n) hh
    have h2 : T.comm h x ∈ S.Vk m n := by
      rw [T.comm]; exact mul_mem (S.conj_mem_Vk h1 hx) (inv_mem hx)
    refine ⟨h2.1, ?_⟩
    change S.out (T.comm h x) = 1
    simp [T.comm, (mem_Vin.1 hh).2]
  decomp x hx := ⟨_, inc_mem_Vin hx.1, decomp_Vk hx⟩
  basis U hU := by
    obtain ⟨a, n', -, ha, hn'⟩ := S.exists_split (hU.mem_nhds (one_mem U))
    let n'' : Lev := ⟨n.1 * n'.1, mul_ne_zero n.2 n'.2⟩
    have hle : S.Vk (m + a) n'' ≤ S.Vk m n := Vk_anti (Nat.le_add_right _ _) (dvd_mul_right _ _)
    refine ⟨S.Vk (m + a) n'', fun x hx => ?_, S.isOpen_Vk _ _, fun x hx =>
      ⟨_, inc_mem_Vin (hle hx).1, ha _ (Cg_anti (Nat.le_add_left _ _) hx.1),
        decomp_Vk (hle hx)⟩⟩
    have hin : S.inc (S.cmp x) ∈ U := ha _ (Cg_anti (Nat.le_add_left _ _) hx.1)
    have hout : S.out x ∈ U := hn' (out_mem_Uo' (Cx.K_anti (m := n') (n := n'')
      (dvd_mul_left _ _) (S.mem_Vk.1 hx).2))

    change x ∈ U
    rw [← S.inc_cmp_mul_out x]
    exact mul_mem hin hout
  pow N hN a ha := by
    obtain ⟨b, -, -, hb, -⟩ := S.exists_split (hN.mem_nhds (one_mem N))
    refine ⟨b, ?_⟩
    rw [← eq_inc_of_Vin ha, ← map_pow]
    exact hb _ (Cg_anti (Nat.le_add_left _ _) (pow_pow_mem_Cg le_rfl ha.1 b))

end

end LayerPart.AB
