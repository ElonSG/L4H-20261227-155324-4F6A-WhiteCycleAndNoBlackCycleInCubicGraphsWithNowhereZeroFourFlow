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

def incident : Fin 12 → Fin 18 × Fin 18 × Fin 18 :=
  ![(4,7,15),(1,6,17),(5,8,13),(5,7,17),(3,11,14),(2,9,14),
    (1,10,12),(4,9,16),(0,11,12),(2,10,13),(3,6,15),(0,8,16)]

def selected (M : Finset (Fin 18)) (e : Fin 18) : ℕ :=
  if e ∈ M then 1 else 0

theorem degree_from_incident (M : Finset (Fin 18)) (v : Fin 12) :
    degree M v = selected M (incident v).1 +
      selected M (incident v).2.1 + selected M (incident v).2.2 := by
  have incidence : ∀ (w : Fin 12) (e : Fin 18),
      ((if a e = w then 1 else 0 : ℕ) + (if b e = w then 1 else 0)) =
        if e ∈ ({(incident w).1, (incident w).2.1, (incident w).2.2} :
          Finset (Fin 18)) then 1 else 0 := by
    decide
  have firstDistinct : ∀ w : Fin 12, (incident w).1 ≠ (incident w).2.1 := by
    decide
  have outerDistinct : ∀ w : Fin 12, (incident w).1 ≠ (incident w).2.2 := by
    decide
  have lastDistinct : ∀ w : Fin 12, (incident w).2.1 ≠ (incident w).2.2 := by
    decide
  have hsum : degree M v = ∑ e : Fin 18,
      if e ∈ ({(incident v).1, (incident v).2.1, (incident v).2.2} :
        Finset (Fin 18)) then selected M e else 0 := by
    unfold degree
    have hfilter : Finset.univ.filter (fun e => e ∈ M) = M := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    conv_lhs => rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    rw [incidence]
    by_cases hM : e ∈ M <;> by_cases hI : e ∈
      ({(incident v).1, (incident v).2.1, (incident v).2.2} : Finset (Fin 18)) <;>
      simp [selected, hM, hI]
  rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [Finset.sum_insert, firstDistinct v, outerDistinct v, lastDistinct v,
    Nat.add_assoc]

def matchingEven : Finset (Fin 18) := {0,1,2,3,4,5}
def matchingOdd1 : Finset (Fin 18) := {0,1,3,7,9,13}
def matchingOdd2 : Finset (Fin 18) := {1,2,5,11,15,16}

def crosses (mask : Fin 2048) (e : Fin 18) : Bool :=
  mask.val.testBit (a e).val != mask.val.testBit (b e).val

def verticesOnSide (mask : Fin 2048) : Finset (Fin 12) :=
  Finset.univ.filter (fun v => mask.val.testBit v.val)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem nontrivial_cut_check (mask : Fin 2048)
    (hmin : 2 ≤ (verticesOnSide mask).card) (hmax : (verticesOnSide mask).card ≤ 10) :
    4 ≤ (Finset.univ.filter (fun e => crosses mask e = true)).card := by
  decide +revert

theorem matching_cases (M : Finset (Fin 18))
    (hmarked : (1 : Fin 18) ∈ M) (hdeg : ∀ v, degree M v = 1) :
    M = matchingEven ∨ M = matchingOdd1 ∨ M = matchingOdd2 := by
  have h0 := (degree_from_incident M 0).symm.trans (hdeg 0)
  have h1 := (degree_from_incident M 1).symm.trans (hdeg 1)
  have h2 := (degree_from_incident M 2).symm.trans (hdeg 2)
  have h3 := (degree_from_incident M 3).symm.trans (hdeg 3)
  have h4 := (degree_from_incident M 4).symm.trans (hdeg 4)
  have h5 := (degree_from_incident M 5).symm.trans (hdeg 5)
  have h6 := (degree_from_incident M 6).symm.trans (hdeg 6)
  have h7 := (degree_from_incident M 7).symm.trans (hdeg 7)
  have h8 := (degree_from_incident M 8).symm.trans (hdeg 8)
  have h9 := (degree_from_incident M 9).symm.trans (hdeg 9)
  have h10 := (degree_from_incident M 10).symm.trans (hdeg 10)
  have h11 := (degree_from_incident M 11).symm.trans (hdeg 11)
  norm_num [incident] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hm : selected M 1 = 1 := ite_eq_left hmarked
  have mem (i : Fin 18) : i ∈ M ↔ selected M i = 1 := by
    by_cases h : i ∈ M <;> simp [selected, h]
  by_cases hx : selected M 7 = 1
  · right
    left
    ext i
    rw [mem]
    fin_cases i <;> simp [matchingOdd1] <;> omega
  · by_cases hy : selected M 3 = 1
    · left
      ext i
      rw [mem]
      fin_cases i <;> simp [matchingEven] <;> omega
    · right
      right
      ext i
      rw [mem]
      fin_cases i <;> simp [matchingOdd2] <;> omega

theorem exact_matching_cases (M : Finset (Fin 18)) :
    ((1 : Fin 18) ∈ M ∧ ∀ v, degree M v = 1) ↔
      M = matchingEven ∨ M = matchingOdd1 ∨ M = matchingOdd2 := by
  constructor
  · rintro ⟨hmarked, hdeg⟩
    exact matching_cases M hmarked hdeg
  · rintro (rfl | rfl | rfl) <;> decide

def circuitPairs (vertices : List (Fin 12)) : Finset (Fin 12 × Fin 12) :=
  ((vertices.zip (vertices.rotate 1)).map fun (u, v) => (min u v, max u v)).toFinset

abbrev complementCircuits (M : Finset (Fin 18)) (x y : List (Fin 12)) : Prop :=
  x.Nodup ∧ y.Nodup ∧ 3 ≤ x.length ∧ 3 ≤ y.length ∧
    Disjoint x.toFinset y.toFinset ∧ x.toFinset ∪ y.toFinset = Finset.univ ∧
    (Finset.univ \ M).image edge = circuitPairs x ∪ circuitPairs y

theorem matching_cycles :
    complementCircuits matchingEven [0,3,1,10] [2,11,7,5,4,8,6,9] ∧
    complementCircuits matchingOdd1 [0,7,11,2,3,1,10] [4,8,6,9,5] ∧
    complementCircuits matchingOdd2 [0,7,5,4,10,1,3] [2,11,8,6,9] := by
  decide

#print axioms explicit_witness
#print axioms exact_matching_cases
#print axioms matching_cycles
#print axioms nontrivial_cut_check

end OddOnlyWhite
