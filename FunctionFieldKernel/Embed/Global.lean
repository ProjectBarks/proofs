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

public import FunctionFieldKernel.Embed.QGrp
public import FunctionFieldKernel.Iface.Arith

/-!
# Local norm groups and the local-global principles for quadratic norms
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace KernelCore.Embed

noncomputable section

theorem isNorm_neg_self {K : Type*} [CommRing K] (a : K) : IsNorm a (-a) := ⟨0, 1, by ring⟩

theorem mem_sup_nrms {K : Type*} [Field K] {a b : K} {c : Kˣ} :
    c ∈ nrms a ⊔ nrms b ↔ ∃ m : Kˣ, IsNorm a m ∧ IsNorm b (c * m) := by
  rw [Subgroup.mem_sup]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩
    refine ⟨m, mem_nrms.1 hm, ?_⟩
    have := (mem_nrms.1 hn).mul (isNorm_sq b m)
    convert this using 1
    simp only [Units.val_mul]; ring
  · rintro ⟨m, hm, hn⟩
    refine ⟨m⁻¹, inv_mem (mem_nrms.2 hm), c * m, mem_nrms.2 hn, ?_⟩
    rw [mul_comm, mul_inv_cancel_right]

variable {k : Type} [Field k] [FFld k]

/-- The embedding `kˣ → k_vˣ`. -/
def embU (v : Place k) : kˣ →* (Kv v)ˣ := Units.map (algebraMap k (Kv v) : k →* Kv v)

/-- Local norms at `v`. -/
def lnmF (a : k) (v : Place k) : Subgroup kˣ := (nrms (algebraMap k (Kv v) a)).comap (embU v)

theorem mem_lnmF {a : k} {v : Place k} {x : kˣ} :
    x ∈ lnmF a v ↔ IsNorm (algebraMap k (Kv v) a) (algebraMap k (Kv v) x) := mem_nrms

theorem mem_lnmF_of_locSq (a : k) {v : Place k} {x : kˣ} (h : LocSq v x) : x ∈ lnmF a v := by
  obtain ⟨y, hy⟩ := h
  exact mem_lnmF.2 (by rw [hy, ← sq]; exact isNorm_sq _ y)

variable [RatF k]

/-- Local norms at `∞`. -/
def lnmI (a : k) : Subgroup kˣ :=
  (nrms (toInf k a)).comap (Units.map (toInf k : k →* Kinf k))

theorem mem_lnmI {a : k} {x : kˣ} : x ∈ lnmI a ↔ IsNorm (toInf k a) (toInf k x) := mem_nrms

theorem mem_lnmI_of_infSq (a : k) {x : kˣ} (h : InfSq (x : k)) : x ∈ lnmI a := by
  obtain ⟨y, hy⟩ := h
  exact mem_lnmI.2 (by rw [hy, ← sq]; exact isNorm_sq _ y)

variable (k) in
/-- **Hasse's norm theorem** for quadratic extensions. -/
def HasseNorm : Prop :=
  ∀ a b : k, a ≠ 0 → b ≠ 0 →
    (∀ v : Place k, IsNorm (algebraMap k (Kv v) a) (algebraMap k (Kv v) b)) →
    IsNorm (toInf k a) (toInf k b) → IsNorm a b

variable (k) in
/-- **Embedding criterion.** If no place at which `(a, b)` ramifies splits in `k(√f)`, then
`f` is the square of a pure quaternion of `(a, b)`. -/
def RepCrit : Prop :=
  ∀ a b f : k, a ≠ 0 → b ≠ 0 → ¬ IsSquare f →
    (∀ v : Place k, ¬ IsNorm (algebraMap k (Kv v) a) (algebraMap k (Kv v) b) → ¬ LocSq v f) →
    (¬ IsNorm (toInf k a) (toInf k b) → ¬ InfSq f) → Rep a b f

variable (k) in
/-- **The binorm principle.** `c` is a product of a norm from `k(√a)` and a norm from
`k(√b)` when this holds at every place, `∞` included. -/
def Binorm : Prop :=
  ∀ a b : k, a ≠ 0 → b ≠ 0 → ∀ c : kˣ, (∀ v : Place k, c ∈ lnmF a v ⊔ lnmF b v) →
    c ∈ lnmI a ⊔ lnmI b → c ∈ nrms a ⊔ nrms b

variable (k) in
/-- The local-global principles for quadratic norms. -/
structure NormApi : Prop where
  hasse : HasseNorm k
  rep : RepCrit k
  binorm : Binorm k

end

end KernelCore.Embed
