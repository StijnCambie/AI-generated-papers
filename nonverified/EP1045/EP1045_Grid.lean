import Std

/-! Appendix. All 320 × 8 × 20 tests use exact rationals. The column index
1 denotes the star test. For each comparison we certify 9/10000 extra slack. -/
namespace ShortChords.Grid
def y (i : Nat) : Rat := ((i : Rat) / 320) ^ 2
def s (i : Nat) : Rat := (11 * y i - (y i) ^ 3) / 14
def tau (k : Nat) : Rat := 4 * y (k + 1) / (5 + 4 * y (k + 1))
def x (j : Nat) : Rat := ((j : Rat) / 24) ^ 2

def envelope (k l i : Nat) : Rat :=
  let r := y k
  let R := y (k + 1)
  let a := (l : Rat)
  let C : Rat := 171 / 100
  if k = 0 then 2 * C * R / (max (y i) R) ^ 2
  else
    let u := a * y i / R
    let p := a + (if l < 8 then (u.floor : Rat) else u - 1)
    if p + 1 ≤ a / r then 2 * a * (C * a / r - p - 1) / (p * (p + 1))
    else 0

def profile (j : Nat) (z : Rat) : Rat :=
  if j = 1 then z ^ 2 + 5 * z ^ 4 / 3
  else
    let u := x j
    if z ≤ u then (1 - u) ^ 2 * z ^ 2 / (2 * u) + z ^ 4 / (14 * u ^ 3)
    else 11 * z / 7 - u - (1 - u / 2) * z ^ 2

def increment (j i : Nat) : Rat := profile j (s (i + 1)) - profile j (s i)

def lhs (k l j : Nat) : Rat :=
  ((List.range 320).map fun i => envelope k l i * increment j i).sum

def B (j : Nat) : Rat :=
  let v : Rat := (24 - (j : Rat)) / (24 + (j : Rat))
  x j - 1 + 4 * ((List.range 16).map fun d =>
    v ^ (2*d+1) / ((2*d+1 : Nat) : Rat)).sum

def rhs (k j : Nat) : Rat :=
  if j = 1 then (2 - tau k) / 3
  else B j - tau k / 2 * (1 - x j) ^ 2 - 1 / (2 * ((j : Rat) - 1) ^ 2)

def check : Bool :=
  let indices := List.range 320
  let columns := (List.range 20).map fun b => (b+1, indices.map (increment (b+1)))
  indices.all fun k =>
    (List.range 8).all fun a =>
      let row := indices.map (envelope k (a+1))
      columns.all fun col =>
        decide ((List.zipWith (· * ·) row col.2).sum + (9/10000 : Rat) < rhs k col.1)

theorem sound (h : check = true) (k l j : Nat)
    (hk : k < 320) (hl : 1 ≤ l) (hl' : l ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 20) :
    lhs k l j + 9/10000 < rhs k j := by
  obtain ⟨a, rfl⟩ : ∃ a : Nat, l = a + 1 := ⟨l-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, j = b + 1 := ⟨j-1, by omega⟩
  unfold check at h
  have hr := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have hc := List.all_eq_true.mp hr a (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hc _ (List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩)
  simpa only [List.zipWith_map, List.zipWith_self, decide_eq_true_eq, lhs] using hd
end ShortChords.Grid


namespace ShortChords.Grid
set_option maxHeartbeats 0 in
theorem evaluated : check = true := by native_decide

theorem finite_margin (k l j : Nat)
    (hk : k < 320) (hl : 1 ≤ l) (hl' : l ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 20) :
    lhs k l j + 9/10000 < rhs k j :=
  sound evaluated k l j hk hl hl' hj hj'

#print axioms sound
#print axioms finite_margin
end ShortChords.Grid
