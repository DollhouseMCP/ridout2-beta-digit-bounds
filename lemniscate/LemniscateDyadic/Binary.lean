import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace LemniscateDyadic.Binary

private theorem rounding (x base : ℝ) (n : ℕ) :
    ∃ p : ℤ, |base ^ n * x - (p : ℝ)| < 1 := by
  let y := base ^ n * x
  exact ⟨⌊y⌋, by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    linarith [Int.lt_floor_add_one y]⟩

private theorem scale (x base : ℝ) (hb : 0 < base) (p : ℤ) (n : ℕ) :
    base ^ n * |x - (p : ℝ) / base ^ n| =
      |base ^ n * x - (p : ℝ)| := by
  have h : (0 : ℝ) < base ^ n := pow_pos hb _
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h]
  congr 1
  field_simp

private theorem rpow_neg_nat (base : ℝ) (hb : 0 ≤ base) (n : ℕ) :
    base ^ (-(n : ℝ)) = (base ^ n)⁻¹ := by
  rw [Real.rpow_neg hb, Real.rpow_natCast]

theorem sharp_base (x base : ℝ) (hb : 0 < base) (n : ℕ) :
    ∃ p : ℤ, |x - (p : ℝ) / base ^ n| < base ^ (-(n : ℝ)) := by
  obtain ⟨p, hp⟩ := rounding x base n
  exact ⟨p, by
    rw [rpow_neg_nat base hb.le, ← one_div, lt_div_iff₀ (pow_pos hb _)]
    rwa [mul_comm, scale x base hb]⟩

theorem pure_of_partly_base (x : ℝ) (base : ℕ) (hb : 2 ≤ base)
    (h : ∀ (δ ν : ℝ), 0 ≤ δ → δ < 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * base ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) < |x - (p : ℝ) / (q : ℝ)|) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (base : ℝ) ^ (-(1 + ε) * (n : ℝ)) < |x - (p : ℝ) / (base : ℝ) ^ n| := by
  intro ε hε
  obtain ⟨Q, _, hQ⟩ := h 0 (1 + ε) le_rfl zero_lt_one (by linarith)
  refine ⟨Q, fun n hn p => ?_⟩
  have hn' : Q ≤ base ^ n := hn.trans ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hb n))
  have hbound := hQ p (base ^ n) 1 n hn' le_rfl (by simp) (by simp)
  have hbR : (0 : ℝ) ≤ base := Nat.cast_nonneg _
  have he : ((base : ℝ) ^ n) ^ (-(1 + ε)) = (base : ℝ) ^ (-(1 + ε) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbR, mul_comm (n : ℝ)]
  simpa only [Nat.cast_pow, he] using hbound

theorem exponents_base (x base : ℝ) (hb : 0 < base)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      base ^ (-(1 + ε) * (n : ℝ)) < |x - (p : ℝ) / base ^ n|) :
    (sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |x - (p : ℝ) / base ^ n| < base ^ (-(n : ℝ) * ν)} = 1) ∧
    (sSup {v : ℝ | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |base ^ n * x - (p : ℝ)| < base ^ (-(n : ℝ) * v)} = 0) := by
  let S : Set ℝ := {ν | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |x - (p : ℝ) / base ^ n| < base ^ (-(n : ℝ) * ν)}
  let T : Set ℝ := {v | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |base ^ n * x - (p : ℝ)| < base ^ (-(n : ℝ) * v)}
  have hS : (1 : ℝ) ∈ S := ⟨by norm_num, fun N => ⟨N, le_rfl, by simpa using sharp_base x base hb N⟩⟩
  have hT : (0 : ℝ) ∈ T := ⟨le_rfl, fun N => ⟨N, le_rfl, by simpa using rounding x base N⟩⟩
  have hSupper : (1 : ℝ) ∈ upperBounds S := by
    intro ν hν
    by_contra! hlarge
    obtain ⟨N, hN⟩ := h (ν - 1) (by linarith)
    obtain ⟨n, hn, p, hp⟩ := hν.2 N
    have hb := hN n hn p
    have he : -(1 + (ν - 1)) * (n : ℝ) = -(n : ℝ) * ν := by ring
    rw [he] at hb
    exact (not_lt_of_ge hb.le) hp
  have hTupper : (0 : ℝ) ∈ upperBounds T := by
    intro v hv
    by_contra! hpositive
    have hvS : 1 + v ∈ S := by
      refine ⟨by linarith, fun N => ?_⟩
      obtain ⟨n, hn, p, hp⟩ := hv.2 N
      refine ⟨n, hn, p, ?_⟩
      rw [← scale x base hb, mul_comm] at hp
      have hbound := (lt_div_iff₀ (pow_pos hb n)).2 hp
      have he : base ^ (-(n : ℝ) * (1 + v)) =
          base ^ (-(n : ℝ) * v) / base ^ n := by
        rw [← Real.rpow_natCast base n, ← Real.rpow_sub hb]
        congr 1
        ring
      rwa [he]
    have := hSupper hvS
    linarith
  exact ⟨le_antisymm (csSup_le ⟨1, hS⟩ hSupper) (le_csSup ⟨1, hSupper⟩ hS),
    le_antisymm (csSup_le ⟨0, hT⟩ hTupper) (le_csSup ⟨0, hTupper⟩ hT)⟩

theorem sharp (x : ℝ) (n : ℕ) :
    ∃ p : ℤ, |x - (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ)) :=
  sharp_base x 2 (by norm_num) n

theorem pure_of_partly (x : ℝ)
    (h : ∀ (δ ν : ℝ), 0 ≤ δ → δ < 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * 2 ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) < |x - (p : ℝ) / (q : ℝ)|) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) < |x - (p : ℝ) / (2 : ℝ) ^ n| :=
  pure_of_partly_base x 2 le_rfl h

theorem exponents (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) < |x - (p : ℝ) / (2 : ℝ) ^ n|) :
    (sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |x - (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * ν)} = 1) ∧
    (sSup {v : ℝ | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(2 : ℝ) ^ n * x - (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)} = 0) :=
  exponents_base x 2 (by norm_num) h

end LemniscateDyadic.Binary
