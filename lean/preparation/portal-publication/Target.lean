import Mathlib.Data.Set.Lattice.Indexed

/-- The powers of a fixed base, starting with exponent zero. -/
def hooshmandFixedBasePowers (k : ℕ) : Set ℤ :=
  Set.range (fun m : ℕ => (k : ℤ) ^ m)

/-- The zeroth difference is the input set. Each successor takes all pairwise differences. -/
def hooshmandIteratedDifference (A : Set ℤ) : ℕ → Set ℤ
  | 0 => A
  | n + 1 =>
      {z | ∃ a ∈ hooshmandIteratedDifference A n,
           ∃ b ∈ hooshmandIteratedDifference A n, b - a = z}

/-- The union uses the positive iterates, as in Section 1. -/
def hooshmandDifferenceUnion (A : Set ℤ) : Set ℤ :=
  ⋃ n : ℕ, hooshmandIteratedDifference A (n + 1)

/-- Problem 3.24(ii), including the clause with zero adjoined. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let A := hooshmandFixedBasePowers k
    (∀ n : ℕ, hooshmandIteratedDifference A n ≠ hooshmandDifferenceUnion A) ∧
    hooshmandDifferenceUnion (insert 0 A) = Set.univ ∧
    (∀ n : ℕ, hooshmandIteratedDifference (insert 0 A) n ≠
      hooshmandDifferenceUnion (insert 0 A))
