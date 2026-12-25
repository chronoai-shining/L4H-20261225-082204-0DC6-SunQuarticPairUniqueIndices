import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace QuarticPair

set_option maxHeartbeats 5000000 in
/-- A residue test on the four coordinates, independent of the input n. -/
private theorem localResidues :
    ∀ a b c d : Fin 16,
      (25 * (a.val ^ 4 + b.val ^ 2) + c.val ^ 4 + d.val ^ 2) % 16 = 0 →
        a.val % 2 = 0 ∧ b.val % 4 = 0 ∧ c.val % 2 = 0 ∧ d.val % 4 = 0 := by
  decide +kernel

theorem divisibleCoordinates {n a b c d : Nat}
    (h : sunQuarticPair (16 * n) (a,b,c,d)) :
    a % 2 = 0 ∧ b % 4 = 0 ∧ c % 2 = 0 ∧ d % 4 = 0 := by
  change 25 * (16 * n) = 25 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2 at h
  have h0 : (25 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2) % 16 = 0 := by omega
  have residue := localResidues ⟨a % 16, Nat.mod_lt _ (by decide)⟩
    ⟨b % 16, Nat.mod_lt _ (by decide)⟩ ⟨c % 16, Nat.mod_lt _ (by decide)⟩
    ⟨d % 16, Nat.mod_lt _ (by decide)⟩
  dsimp at residue
  have h1 : (25 * ((a % 16) ^ 4 + (b % 16) ^ 2)
      + (c % 16) ^ 4 + (d % 16) ^ 2) % 16 = 0 := by
    have ha : a % 16 ≡ a [MOD 16] := Nat.mod_modEq _ _
    have hb : b % 16 ≡ b [MOD 16] := Nat.mod_modEq _ _
    have hc : c % 16 ≡ c [MOD 16] := Nat.mod_modEq _ _
    have hd : d % 16 ≡ d [MOD 16] := Nat.mod_modEq _ _
    have congruence := (((ha.pow 4).add (hb.pow 2)).mul_left 25).add (hc.pow 4) |>.add (hd.pow 2)
    have zero : 25 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2 ≡ 0 [MOD 16] := by
      simpa only [Nat.ModEq, Nat.zero_mod] using h0
    simpa only [Nat.ModEq, Nat.zero_mod] using congruence.trans zero
  have parts := residue h1
  omega

abbrev Quad := Nat × Nat × Nat × Nat

def scale : Quad → Quad
  | (a,b,c,d) => (2*a,4*b,2*c,4*d)

def shrink : Quad → Quad
  | (a,b,c,d) => (a/2,b/4,c/2,d/4)

theorem shrink_scale (u : Quad) : shrink (scale u) = u := by
  rcases u with ⟨a,b,c,d⟩
  simp only [shrink, scale, Prod.mk.injEq]
  omega

theorem scale_shrink {n : Nat} {t : Quad} (h : sunQuarticPair (16 * n) t) :
    scale (shrink t) = t := by
  rcases t with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd⟩ := divisibleCoordinates h
  simp only [scale, shrink, Prod.mk.injEq]
  omega

theorem scale_iff (n : Nat) (u : Quad) : sunQuarticPair (16 * n) (scale u) ↔ sunQuarticPair n u := by
  rcases u with ⟨a,b,c,d⟩
  change 25 * (16 * n) = 25 * ((2*a)^4 + (4*b)^2) + (2*c)^4 + (4*d)^2 ↔
    25 * n = 25 * (a^4 + b^2) + c^4 + d^2
  have factor : 25 * ((2*a)^4 + (4*b)^2) + (2*c)^4 + (4*d)^2 =
    16 * (25 * (a^4 + b^2) + c^4 + d^2) := by ring
  rw [factor]
  omega

def scalingEquiv (n : Nat) :
    {u : Quad // sunQuarticPair n u} ≃ {t : Quad // sunQuarticPair (16 * n) t} where
  toFun u := ⟨scale u.val, (scale_iff n u.val).2 u.property⟩
  invFun t := ⟨shrink t.val, (scale_iff n (shrink t.val)).1 (by
    rw [scale_shrink t.property]
    exact t.property)⟩
  left_inv u := Subtype.ext (shrink_scale u.val)
  right_inv t := Subtype.ext (scale_shrink t.property)

def unique (n : Nat) : Prop :=
  ∃ t : Quad, sunQuarticPair n t ∧ ∀ u, sunQuarticPair n u → u = t

theorem unique_sixteen (n : Nat) : unique (16 * n) ↔ unique n := by
  constructor
  · rintro ⟨t, ht, only⟩
    have hv : sunQuarticPair n (shrink t) := (scalingEquiv n).symm ⟨t, ht⟩ |>.property
    refine ⟨shrink t, hv, fun u hu => ?_⟩
    rw [← shrink_scale u, only (scale u) ((scale_iff n u).2 hu)]
  · rintro ⟨u, hu, only⟩
    refine ⟨scale u, (scale_iff n u).2 hu, fun t ht => ?_⟩
    have hv : sunQuarticPair n (shrink t) := (scalingEquiv n).symm ⟨t, ht⟩ |>.property
    rw [← scale_shrink ht, only (shrink t) hv]

def seeds : List Nat := [7,8,23,44,47]

def primitiveStatement : Prop := ∀ n, n % 16 ≠ 0 → unique n → n ∈ seeds

theorem reduce_target : wishpool_target_prop ↔ primitiveStatement := by
  change (∀ n, unique n → n = 0 ∨ ∃ k m : Nat, m ∈ seeds ∧ n = 16 ^ k * m) ↔ _
  constructor
  · intro whole n hn hu
    rcases whole n hu with hzero | ⟨k,m,hm,eq⟩
    · omega
    · cases k with
      | zero => simpa [eq] using hm
      | succ k =>
        have mul : n = 16 * (16 ^ k * m) := by
          rw [eq, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
        omega
  · intro primitive n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hu
      by_cases hzero : n = 0
      · exact Or.inl hzero
      by_cases divisible : n % 16 = 0
      · have eq : n = 16 * (n / 16) := by omega
        have smaller : n / 16 < n := by omega
        have reduced : unique (n / 16) := (unique_sixteen _).mp (eq ▸ hu)
        rcases ih (n / 16) smaller reduced with zero | ⟨k,m,hm,large⟩
        · omega
        · right
          refine ⟨k+1,m,hm,?_⟩
          calc
            n = 16 * (16 ^ k * m) := by rw [← large, ← eq]
            _ = 16 ^ (k+1) * m := by rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
      · exact Or.inr ⟨0,n,primitive n divisible hu,by simp⟩

end QuarticPair
