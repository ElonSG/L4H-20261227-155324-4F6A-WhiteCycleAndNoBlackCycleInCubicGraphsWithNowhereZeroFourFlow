import Mathlib

open scoped BigOperators

namespace FlowCombination

variable {V E : Type} [DecidableEq V]

def out (a : E → V) (D : Finset E) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e ∈ D, if a e = v then f e else 0

def balanced (a b : E → V) (D : Finset E) (f : E → ℤ) : Prop :=
  ∀ v, out a D f v = out b D f v

theorem out_add_twice (a : E → V) (D : Finset E) (f g : E → ℤ) (v : V) :
    out a D (fun e => f e + 2 * g e) v = out a D f v + 2 * out a D g v := by
  simp only [out, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  split <;> simp_all

theorem fourFlow_of_unit_cover (a b : E → V) (D : Finset E) (f g : E → ℤ)
    (hf : balanced a b D f) (hg : balanced a b D g)
    (f_unit : ∀ e ∈ D, -1 ≤ f e ∧ f e ≤ 1)
    (g_unit : ∀ e ∈ D, -1 ≤ g e ∧ g e ≤ 1)
    (cover : ∀ e ∈ D, f e ≠ 0 ∨ g e ≠ 0) :
    ∃ h : E → ℤ, (∀ e ∈ D, h e ≠ 0 ∧ -3 ≤ h e ∧ h e ≤ 3) ∧
      balanced a b D h := by
  refine ⟨fun e => f e + 2 * g e, ?_, ?_⟩
  · intro e he
    obtain ⟨hfl, hfu⟩ := f_unit e he
    obtain ⟨hgl, hgu⟩ := g_unit e he
    change f e + 2 * g e ≠ 0 ∧ -3 ≤ f e + 2 * g e ∧ f e + 2 * g e ≤ 3
    refine ⟨?_, by omega, by omega⟩
    rcases cover e he with fc | gc <;> omega
  · intro v
    rw [out_add_twice, out_add_twice, hf v, hg v]

#print axioms fourFlow_of_unit_cover

end FlowCombination
