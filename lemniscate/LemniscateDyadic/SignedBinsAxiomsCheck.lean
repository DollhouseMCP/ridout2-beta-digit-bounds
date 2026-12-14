import LemniscateDyadic.SignedBins

/-! Verify the original type, each new length and the literal Ω specialization.
Each declaration in SignedBins is audited individually below. -/

set_option autoImplicit false
set_option warningAsError true

namespace LemniscateDyadic

open MeasureTheory QuadraticPi SeparatedWeightPA PAWeightGeometry
open SiegelLandau LemniscateInterpolationMatrix FinitePrimes

-- The original statement specializes the same predicate at its old length.
example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε (profileTupleLength S ε) :=
  omega_siegel_landau_twosided_finite_S_explicit S ε hε

example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε
      (tupleLength (profileStep ε) * (4 * binResolution S ε + 1)^S.card) :=
  omega_siegel_landau_twosided_finite_S_symmetric S ε hε

example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε
      ((tupleLength (profileStep ε) - 1) * (4 * binResolution S ε + 1)^S.card + 1) :=
  omega_siegel_landau_twosided_finite_S_symmetric_sharp S ε hε

example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε
      (tupleLength (profileStep ε) * (3 * binResolution S ε + 1)^S.card) :=
  omega_siegel_landau_twosided_finite_S_signed S ε hε

example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε
      ((tupleLength (profileStep ε) - 1) * (3 * binResolution S ε + 1)^S.card + 1) :=
  omega_siegel_landau_twosided_finite_S_signed_sharp S ε hε

-- State the conclusion directly with Ω and the prime-power products.
example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    let N := (tupleLength (profileStep ε) - 1) * (3 * binResolution S ε + 1)^S.card + 1
    ¬ ∃ (p : Fin N → ℤ) (q : Fin N → ℕ),
      Function.Injective (fun i => (p i : ℝ)/(q i : ℝ)) ∧
      AboveThresholds (successiveThresholds N (separationParameter (profileStep_pos hε)))
        (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (profileMinWeight ε : ℝ) ≤ Real.log (q i : ℝ) ∧
        p i ≠ 0 ∧ Nat.Coprime (p i).natAbs (q i)) ∧
      (∀ i, |Lemniscate.Omega - (p i : ℝ)/(q i : ℝ)| ≤
        ((∏ r ∈ S, r ^ (p i).natAbs.factorization r : ℕ) : ℝ) *
          ((∏ r ∈ S, r ^ (q i).factorization r : ℕ) : ℝ) * (q i : ℝ)^(-(2+(ε : ℝ)))) :=
  omega_siegel_landau_twosided_finite_S_signed_sharp S ε hε

-- Concrete applications at all three boundary sets.
example (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple ∅ ε hε (tupleLength (profileStep ε)) :=
  omega_signed_nonprime ∅ (by simp) ε hε

example : ExcludesProfileTuple {2} 1 (by norm_num) ((tupleLength (profileStep 1) - 1) * 52 + 1) := by
  rw [← singleton_two_control.2.2.2]
  exact omega_siegel_landau_twosided_finite_S_signed_sharp {2} 1 (by norm_num)

example (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple {0, 1, 4} ε hε (tupleLength (profileStep ε)) := by
  apply omega_signed_nonprime
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> decide

#check omega_siegel_landau_twosided_finite_S_explicit
#check omega_siegel_landau_twosided_finite_S_signed_sharp

#print axioms encodePair
#print axioms decodePair
#print axioms decode_encodePair
#print axioms decodePair_disjoint
#print axioms floorRate
#print axioms floorRate_nonprime
#print axioms floorRate_disjoint
#print axioms denominator_floor_le
#print axioms ordered_fiber
#print axioms fiber_capacity_attained
#print axioms signedBinCount
#print axioms symmetricBinCount
#print axioms signedTupleLength
#print axioms symmetricTupleLength
#print axioms signedBinCount_lt_symmetric
#print axioms symmetricBinCount_lt_binCount
#print axioms signedBinCount_lt_binCount
#print axioms tuple_savings
#print axioms ExcludesProfileTuple
#print axioms omega_signed_of_capacity
#print axioms SiegelLandau.first_gate
#print axioms omega_siegel_landau_twosided_finite_S_symmetric
#print axioms omega_siegel_landau_twosided_finite_S_symmetric_sharp
#print axioms omega_siegel_landau_twosided_finite_S_signed
#print axioms omega_siegel_landau_twosided_finite_S_signed_sharp
#print axioms empty_control
#print axioms singleton_two_control
#print axioms nonprime_control
#print axioms small_rate_control
#print axioms collision_control
#print axioms omega_signed_nonprime

end LemniscateDyadic
