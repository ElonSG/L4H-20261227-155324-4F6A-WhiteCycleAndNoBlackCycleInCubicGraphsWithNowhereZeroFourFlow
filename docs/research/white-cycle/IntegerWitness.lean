import Mathlib

namespace OddOnlyWhite

def edge : Fin 18 → Fin 12 × Fin 12 :=
  ![(8,11),(1,6),(5,9),(4,10),(0,7),(2,3),(1,10),(0,3),(2,11),
    (5,7),(6,9),(4,8),(6,8),(2,9),(4,5),(0,10),(7,11),(1,3)]

def a (e : Fin 18) : Fin 12 := (edge e).1
def b (e : Fin 18) : Fin 12 := (edge e).2

def degree (D : Finset (Fin 18)) (v : Fin 12) : ℕ :=
  ∑ e ∈ D, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))

abbrev balances (D : Finset (Fin 18)) (f : Fin 18 → ℤ) : Prop :=
  ∀ v : Fin 12, (∑ e ∈ D, if a e = v then f e else 0) =
    ∑ e ∈ D, if b e = v then f e else 0

abbrev limits (D : Finset (Fin 18)) (f : Fin 18 → ℤ) : Prop :=
  ∀ e ∈ D, f e ≠ 0 ∧ -3 ≤ f e ∧ f e ≤ 3

def hostFlow : Fin 18 → ℤ :=
  ![1,1,1,-1,-1,1,2,2,2,-2,2,2,-1,-3,-1,-1,-3,-3]

def deletedFlow : Fin 18 → ℤ :=
  ![3,0,2,-1,1,2,-1,-3,-1,-3,-1,2,1,-1,-1,2,-2,1]

theorem explicit_witness :
    (∀ v, degree Finset.univ v = 3) ∧
    limits Finset.univ hostFlow ∧ balances Finset.univ hostFlow ∧
    limits (Finset.univ.erase 1) deletedFlow ∧ balances (Finset.univ.erase 1) deletedFlow := by
  decide +revert

#print axioms explicit_witness

end OddOnlyWhite
