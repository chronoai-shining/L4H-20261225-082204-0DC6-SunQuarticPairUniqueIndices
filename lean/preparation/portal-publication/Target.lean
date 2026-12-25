import Mathlib.Init

def sunQuarticPair (n : Nat) (t : Nat × Nat × Nat × Nat) : Prop :=
  let (a, b, c, d) := t
  25 * n = 25 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2

def wishpool_target_prop : Prop :=
  ∀ n : Nat,
    (∃ t : Nat × Nat × Nat × Nat, sunQuarticPair n t ∧
      ∀ u : Nat × Nat × Nat × Nat, sunQuarticPair n u → u = t) →
    n = 0 ∨ ∃ k m : Nat, m ∈ ([7, 8, 23, 44, 47] : List Nat) ∧ n = 16 ^ k * m
