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

public import HomologyGrowth.AcyclicityTheory.Carrier

@[expose] public section

/-!
# Conical contractibility of posets
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical

variable {α : Type*} [SemilatticeSup α] [OrderBot α]

theorem sup_mem_of_ordC {S : α → Prop} {s : Finset α} (hs : ordC S s) (hne : s.Nonempty) :
    s.sup id ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    rcases s.eq_empty_or_nonempty with rfl | hne'
    · simp
    have h := ih ((isCplx_ordC S).sub _ _ hs (Finset.subset_insert _ _)) hne'
    rcases hs.2 a (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem h) with h' | h'
    · rw [id, sup_eq_right.2 h']; exact Finset.mem_insert_of_mem h
    · rw [id, sup_eq_left.2 h']; exact Finset.mem_insert_self _ _

/-- Chains of `S` below `m`. -/
def below (S : α → Prop) (m : α) : Finset α → Prop := ordC fun x => S x ∧ x ≤ m

/-- If `f` is monotone and extensive on `Y`, maps `Y` into `Y`, and `f x ≥ v` for a fixed
`v ∈ Y` and all `x ∈ Y`, then `Y` is acyclic. -/
theorem pacyc_conical {Y : α → Prop} (f : α → α) (hf : Monotone f) (v : α) (hv : Y v)
    (hfY : ∀ x, Y x → Y (f x)) (hle : ∀ x, Y x → x ≤ f x) (hvf : ∀ x, Y x → v ≤ f x) (k : ℕ) :
    PAcyc Y k := by
  let _ : Orient α := Orient.ofLT α
  let Z : α → Prop := fun x => Y x ∧ v ≤ x
  have hA := isCplx_ordC Y
  have hZ := isCplx_ordC Z
  have htop : ∀ {S : α → Prop} {s : Finset α}, ordC S s → s.Nonempty → S (s.sup id) :=
    fun hs hne => hs.1 _ (sup_mem_of_ordC hs hne)
  have mono : ∀ (S : α → Prop) (m m' : α) c, m ≤ m' → below S m c → below S m' c := fun S m m' c h hc =>
    ⟨fun x hx => ⟨(hc.1 x hx).1, (hc.1 x hx).2.trans h⟩, hc.2⟩
  have sub : ∀ (S S' : α → Prop) m c, (∀ x, S x → S' x) → below S m c → ordC S' c := fun S S' m c h hc =>
    ⟨fun x hx => h x (hc.1 x hx).1, hc.2⟩
  have cone' : ∀ (S : α → Prop) m, S m → ∀ N, Acyc (below S m) N := fun S m hm N =>
    pacyc_cone (v := m) ⟨hm, le_rfl⟩ (fun x hx => Or.inl hx.2) N
  have hZf : ∀ s, ordC Y s → s.Nonempty → Z (f (s.sup id)) := fun s hs hne =>
    ⟨hfY _ (htop hs hne), hvf _ (htop hs hne)⟩
  refine acyc_of_carrier (B := ordC Z) (Φ := fun s => below Z (f (s.sup id)))
    (Ψ := fun t => below Y (t.sup id)) (Θ := fun s => below Y (f (s.sup id)))
    ⟨hA, fun s t _ => sub Z Z _ t fun _ => id, fun s s' t _ h => mono _ _ _ t (hf (Finset.sup_mono h)),
      fun s hs hne => cone' _ _ (hZf s hs hne) _⟩ (isCplx_ordC _).empty
    ⟨hZ, fun s t _ => sub Y Y _ t fun _ => id, fun s s' t _ h => mono _ _ _ t (Finset.sup_mono h),
      fun s hs hne => cone' _ _ (htop hs hne).1 _⟩ (isCplx_ordC _).empty
    ⟨hA, fun s t _ => sub Y Y _ t fun _ => id, fun s s' t _ h => mono _ _ _ t (hf (Finset.sup_mono h)),
      fun s hs hne => cone' _ _ (hZf s hs hne).1 _⟩ ?_ ?_
    (pacyc_cone (S := Z) (v := v) ⟨hv, le_rfl⟩ (fun x hx => Or.inr hx.2) k)
  · intro s hs
    refine ⟨fun x hx => ⟨hs.1 x hx, ?_⟩, hs.2⟩
    exact (hle x (hs.1 x hx)).trans (hf (Finset.le_sup (f := id) hx))
  · intro s t u _ ht
    exact mono Y _ _ u (Finset.sup_le fun x hx => (ht.1 x hx).2)

end
end AcyclicityTheory
