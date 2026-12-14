import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory

namespace LemniscateDyadic.Spec

def partlyDyadic : Prop :=
  ∀ (δ ν : ℝ), 0 ≤ δ → δ < 1 → 1 + δ < ν →
    ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * 2 ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)|

def pureDyadic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
    (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (2 : ℝ) ^ n|

def irrationalityExponent : Prop :=
  sSup {ν : ℝ | 0 < ν ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ)

def approximationExponent : Prop :=
  sSup {v : ℝ | 0 ≤ v ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(2 : ℝ) ^ n * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)} = (0 : ℝ)

end LemniscateDyadic.Spec
