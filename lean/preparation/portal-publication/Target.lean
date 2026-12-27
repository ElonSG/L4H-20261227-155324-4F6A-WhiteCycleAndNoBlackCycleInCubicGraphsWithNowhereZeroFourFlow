import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Order.Basic

def wishpool_target_prop : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (a b : E → V), Nonempty V →
    let degree := fun (D : Finset E) (v : V) =>
      ∑ e ∈ D, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))
    let flow := fun D : Finset E =>
      ∃ f : E → ℤ, (∀ e ∈ D, f e ≠ 0 ∧ -3 ≤ f e ∧ f e ≤ 3) ∧
        ∀ v : V, (∑ e ∈ D, if a e = v then f e else 0) =
          ∑ e ∈ D, if b e = v then f e else 0
    let cycle := fun C : Finset E =>
      C.Nonempty ∧ (∀ v, degree C v = 0 ∨ degree C v = 2) ∧
      ∀ U : Set V, (∀ e ∈ C, a e ∈ U ↔ b e ∈ U) →
        ∀ e ∈ C, ∀ d ∈ C, (a e ∈ U ↔ a d ∈ U)
    let white := fun e : E => flow (Finset.univ.erase e)
    (∀ v, degree Finset.univ v = 3) → flow Finset.univ →
      (∃ C, cycle C ∧ ∀ e ∈ C, white e) ∧
      ¬ ∃ C, cycle C ∧ ∀ e ∈ C, ¬ white e
