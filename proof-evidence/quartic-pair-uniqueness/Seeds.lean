import Scaling
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.ProdSigma

abbrev SunQuarticCounts.Pair := Nat × Nat
abbrev SunQuarticCounts.Quad := Nat × Nat × Nat × Nat

def SunQuarticCounts.score (p : SunQuarticCounts.Pair) : Nat := p.1 ^ 4 + p.2 ^ 2

def SunQuarticCounts.left : List SunQuarticCounts.Pair :=
  ((List.range 4) ×ˢ (List.range 11)).filter fun p => decide (SunQuarticCounts.score p ≤ 100)

def SunQuarticCounts.right : List SunQuarticCounts.Pair :=
  ((List.range 8) ×ˢ (List.range 51)).filter fun p =>
    decide (SunQuarticCounts.score p ≤ 2500 ∧ SunQuarticCounts.score p % 25 = 0)

def SunQuarticCounts.combine (p : SunQuarticCounts.Pair × SunQuarticCounts.Pair) : SunQuarticCounts.Quad :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

theorem SunQuarticCounts.combine_injective : Function.Injective SunQuarticCounts.combine := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
  simp only [SunQuarticCounts.combine, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

def SunQuarticCounts.entries (n : Nat) : List SunQuarticCounts.Quad :=
  ((SunQuarticCounts.left ×ˢ SunQuarticCounts.right).filter fun p => decide (25 * n = 25 * SunQuarticCounts.score p.1 + SunQuarticCounts.score p.2)).map SunQuarticCounts.combine

theorem SunQuarticCounts.entries_nodup (n : Nat) : (SunQuarticCounts.entries n).Nodup := by
  apply List.Nodup.map SunQuarticCounts.combine_injective
  apply List.Nodup.filter
  exact List.Nodup.product
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))

theorem SunQuarticCounts.mem_entries {n : Nat} (hn : n ≤ 100) (t : SunQuarticCounts.Quad) :
    t ∈ SunQuarticCounts.entries n ↔ sunQuarticPair n t := by
  rcases t with ⟨a, b, c, d⟩
  constructor
  · intro h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    have same : p = ((a,b),(c,d)) := SunQuarticCounts.combine_injective eq
    subst p
    simpa only [sunQuarticPair, SunQuarticCounts.score, Nat.add_assoc] using of_decide_eq_true (List.mem_filter.mp hp).2
  · intro h
    change 25 * n = 25 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2 at h
    have l : a ^ 4 + b ^ 2 ≤ 100 := by omega
    have r : c ^ 4 + d ^ 2 ≤ 2500 := by omega
    have divisibility : (c ^ 4 + d ^ 2) % 25 = 0 := by omega
    have ha : a < 4 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hb : b < 11 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    have hc : c < 8 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hd : d < 51 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    refine List.mem_map.mpr ⟨((a,b), (c,d)), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [SunQuarticCounts.left, SunQuarticCounts.right, List.mem_product, List.mem_filter, List.mem_range,
        SunQuarticCounts.score]
      exact ⟨⟨⟨ha, hb⟩, decide_eq_true l⟩, ⟨⟨hc, hd⟩, decide_eq_true ⟨r, divisibility⟩⟩⟩
    · apply decide_eq_true
      simpa only [SunQuarticCounts.score, Nat.add_assoc] using h

namespace SunQuarticCounts

private def seedData : List (Nat × Quad) :=
  [(0, (0,0,0,0)), (7, (1,2,1,7)), (8, (0,2,0,10)),
    (23, (1,3,1,18)), (44, (1,3,5,15)), (47, (1,6,3,13))]

private theorem seedEntries :
    ∀ i : Fin seedData.length, entries (seedData.get i).1 = [(seedData.get i).2] := by
  decide +kernel

private theorem seedBound :
    ∀ i : Fin seedData.length, (seedData.get i).1 ≤ 100 := by decide

private theorem unique_seedData (i : Fin seedData.length) :
    QuarticPair.unique (seedData.get i).1 := by
  have h := seedEntries i
  have corr := mem_entries (seedBound i)
  refine ⟨(seedData.get i).2, ?_, ?_⟩
  · apply (corr _).1
    rw [h]
    exact List.mem_cons_self
  · intro u hu
    have member := (corr _).2 hu
    rw [h] at member
    exact List.mem_singleton.mp member

theorem unique_seeds {n : Nat} (h : n = 0 ∨ n ∈ QuarticPair.seeds) :
    QuarticPair.unique n := by
  simp only [QuarticPair.seeds, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h | h | h <;> subst n
  · exact unique_seedData ⟨0, by decide⟩
  · exact unique_seedData ⟨1, by decide⟩
  · exact unique_seedData ⟨2, by decide⟩
  · exact unique_seedData ⟨3, by decide⟩
  · exact unique_seedData ⟨4, by decide⟩
  · exact unique_seedData ⟨5, by decide⟩

theorem unique_power_of_sixteen (k n : Nat) (h : QuarticPair.unique n) :
    QuarticPair.unique (16 ^ k * n) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
    exact (QuarticPair.unique_sixteen _).2 ih

theorem uniqueness_at_listed_values (n : Nat)
    (h : n = 0 ∨ ∃ k m : Nat, m ∈ QuarticPair.seeds ∧ n = 16 ^ k * m) : QuarticPair.unique n := by
  rcases h with rfl | ⟨k,m,hm,rfl⟩
  · exact unique_seeds (Or.inl rfl)
  · exact unique_power_of_sixteen k m (unique_seeds (Or.inr hm))

end SunQuarticCounts
