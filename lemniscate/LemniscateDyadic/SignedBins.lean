import LemniscateDyadic.SiegelLandauProfiles
import Batteries.Tactic.OpenPrivate

/-!
# Signed bins for reduced separated tuples

For each index, use the offset D plus the numerator floor minus the denominator
floor. Coprimality makes this lossless even when a positive rate rounds to zero.
D = k suffices, and D = 2k gives the symmetric variant. The ordered fiber
argument needs only one entry above the total capacity of fibers of size m - 1.

The analytic estimates and the fixed-profile contradiction below are those of
SiegelLandauProfiles. We open its local lemmas without changing their source.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace LemniscateDyadic

open MeasureTheory QuadraticPi SeparatedWeightPA PAWeightGeometry
open SiegelLandau LemniscateInterpolationMatrix FinitePrimes

open private thresholds_subtuple rate_nonneg rate_le_log log_smooth log_smooth_le
  rounded_rate numerator_height fixed_profile_impossible exp_error_bound
  from LemniscateDyadic.SiegelLandauProfiles

namespace SiegelLandau

/-- Numerator coordinates run up to 2k, denominator coordinates up to D. -/
def encodePair (k D p q : ℕ) (hp : p ≤ 2*k) : Fin (2*k + D + 1) :=
  ⟨D + p - q, by omega⟩

/-- The positive part recovers the numerator, the negative part the denominator. -/
def decodePair (D c : ℕ) (s : Bool) : ℕ :=
  if s then c - D else D - c

theorem decode_encodePair {k D p q : ℕ} (hp : p ≤ 2*k) (hq : q ≤ D)
    (hd : p = 0 ∨ q = 0) (s : Bool) :
    decodePair D (encodePair k D p q hp).val s = if s then p else q := by
  cases s <;> simp [decodePair, encodePair] <;> omega

theorem decodePair_disjoint (D c : ℕ) :
    decodePair D c true = 0 ∨ decodePair D c false = 0 := by
  simp [decodePair]
  omega

/-- The same coordinate function is used on both sides with the common log q. -/
def floorRate (k r n q : ℕ) : ℕ :=
  ⌊(k : ℝ) * (valuationWeight r n / Real.log (q : ℝ))⌋₊

theorem floorRate_nonprime (k r n q : ℕ) (hr : ¬ Nat.Prime r) :
    floorRate k r n q = 0 := by
  simp [floorRate, valuationWeight, Nat.factorization_eq_zero_of_not_prime n hr]

theorem floorRate_disjoint (k r p q : ℕ) (h : Nat.Coprime p q) :
    floorRate k r p q = 0 ∨ floorRate k r q q = 0 := by
  by_cases hr : Nat.Prime r
  · by_cases hp : r ∣ p
    · have hq : ¬ r ∣ q := fun hq =>
        hr.not_dvd_one (by simpa only [h.gcd_eq_one] using Nat.dvd_gcd hp hq)
      right
      simp [floorRate, valuationWeight, Nat.factorization_eq_zero_of_not_dvd hq]
    · left
      simp [floorRate, valuationWeight, Nat.factorization_eq_zero_of_not_dvd hp]
  · exact Or.inl (floorRate_nonprime k r p q hr)

theorem denominator_floor_le (k r q : ℕ) (hq : 1 < (q : ℝ)) :
    floorRate k r q q ≤ k := by
  have hlog := Real.log_pos hq
  have h : valuationWeight r q / Real.log (q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hlog, one_mul]
    exact rate_le_log _ _ (by exact_mod_cast (zero_lt_one.trans hq))
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg k) h

/-- Strictly more than (m-1) slots per color forces an ordered m-subtuple. -/
theorem ordered_fiber {m n : ℕ} {B : Type*} [Fintype B]
    (hn : (m - 1) * Fintype.card B < n) (color : Fin n → B) :
    ∃ (e : Fin m ↪o Fin n) (c : B), ∀ i, color (e i) = c := by
  classical
  let fiber (c : B) := Finset.univ.filter (fun i => color i = c)
  have h : ∃ c, m ≤ (fiber c).card := by
    by_contra! h
    have hs : n = ∑ c : B, (fiber c).card := by
      simpa only [Fintype.card_fin, Finset.card_univ, fiber] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := color) (fun _ _ => Finset.mem_univ _))
    apply hn.not_ge
    calc
      n = ∑ c : B, (fiber c).card := hs
      _ ≤ ∑ _c : B, (m - 1) := Finset.sum_le_sum fun c _ => Nat.le_sub_one_of_lt (h c)
      _ = _ := by simp [mul_comm]
  obtain ⟨c,hc⟩ := h
  let e := (Fin.castLEOrderEmb hc).trans ((fiber c).orderEmbOfFin rfl)
  exact ⟨e,c,fun i => (Finset.mem_filter.mp
    ((fiber c).orderEmbOfFin_mem rfl (Fin.castLEOrderEmb hc i))).2⟩

/-- The extra entry is necessary for arbitrary colorings. A fiber of the second
projection on Fin (m-1) × Fin b cannot contain an embedded Fin m. -/
theorem fiber_capacity_attained (m b : ℕ) (hm : 0 < m) :
    ∃ color : Fin ((m-1)*b) → Fin b,
      ¬ ∃ (e : Fin m ↪o Fin ((m-1)*b)) (c : Fin b), ∀ i, color (e i) = c := by
  let splitIndex : Fin ((m-1)*b) ≃ Fin (m-1) × Fin b := finProdFinEquiv.symm
  refine ⟨fun i => (splitIndex i).2, ?_⟩
  rintro ⟨e, c, hc⟩
  have hi : Function.Injective (fun i => (splitIndex (e i)).1) := by
    intro i j hij
    exact e.injective (splitIndex.injective (Prod.ext hij ((hc i).trans (hc j).symm)))
  have hle := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

def signedBinCount (S : Finset ℕ) (ε : ℚ) : ℕ :=
  (3 * binResolution S ε + 1) ^ S.card

def symmetricBinCount (S : Finset ℕ) (ε : ℚ) : ℕ :=
  (4 * binResolution S ε + 1) ^ S.card

abbrev signedTupleLength (S : Finset ℕ) (ε : ℚ) : ℕ :=
  (tupleLength (profileStep ε) - 1) * signedBinCount S ε + 1

abbrev symmetricTupleLength (S : Finset ℕ) (ε : ℚ) : ℕ :=
  (tupleLength (profileStep ε) - 1) * symmetricBinCount S ε + 1

theorem signedBinCount_lt_symmetric {S : Finset ℕ} (hS : S.Nonempty) (ε : ℚ) :
    signedBinCount S ε < symmetricBinCount S ε := by
  have hk : 0 < binResolution S ε := Nat.succ_pos _
  exact Nat.pow_lt_pow_left (by omega : 3 * binResolution S ε + 1 < 4 * binResolution S ε + 1)
    (Finset.card_pos.mpr hS).ne'

theorem symmetricBinCount_lt_binCount {S : Finset ℕ} (hS : S.Nonempty) (ε : ℚ) :
    symmetricBinCount S ε < binCount S ε := by
  unfold symmetricBinCount binCount
  rw [pow_mul]
  apply Nat.pow_lt_pow_left _ (Finset.card_pos.mpr hS).ne'
  have hk : 0 < binResolution S ε := Nat.succ_pos _
  nlinarith [Nat.mul_pos hk hk]

theorem signedBinCount_lt_binCount {S : Finset ℕ} (hS : S.Nonempty) (ε : ℚ) :
    signedBinCount S ε < binCount S ε :=
  (signedBinCount_lt_symmetric hS ε).trans (symmetricBinCount_lt_binCount hS ε)

/-- Both choices strictly improve the old tuple length, including the first gates. -/
theorem tuple_savings {S : Finset ℕ} (hS : S.Nonempty) (ε : ℚ) :
    let m := tupleLength (profileStep ε)
    signedTupleLength S ε < symmetricTupleLength S ε ∧
    signedTupleLength S ε < m * signedBinCount S ε ∧
    symmetricTupleLength S ε < m * symmetricBinCount S ε ∧
    m * signedBinCount S ε < m * symmetricBinCount S ε ∧
    m * symmetricBinCount S ε < profileTupleLength S ε := by
  let m := tupleLength (profileStep ε)
  have hm : 1 < m := by unfold m tupleLength dimensionHalf; omega
  have hb : 1 < signedBinCount S ε := by
    have hk : 0 < binResolution S ε := Nat.succ_pos _
    exact one_lt_pow₀ (by omega : 1 < 3 * binResolution S ε + 1) (Finset.card_pos.mpr hS).ne'
  have h34 := signedBinCount_lt_symmetric hS ε
  have hs (b : ℕ) (hb : 1 < b) : (m-1) * b + 1 < m * b := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right b hm.le
    rw [one_mul] at this
    omega
  refine ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h34 (by omega : 0 < m-1)) 1,
    hs _ hb, hs _ (hb.trans h34), Nat.mul_lt_mul_of_pos_left h34 (tupleLength_pos _), ?_⟩
  unfold profileTupleLength
  rw [mul_comm (binCount S ε)]
  exact Nat.mul_lt_mul_of_pos_left (symmetricBinCount_lt_binCount hS ε) (tupleLength_pos _)

end SiegelLandau

/-- The original tuple predicate with just its length made a parameter. -/
def ExcludesProfileTuple (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) (N : ℕ) : Prop :=
    ¬ ∃ (p : Fin N → ℤ) (q : Fin N → ℕ),
      Function.Injective (fun i => (p i : ℝ)/(q i : ℝ)) ∧
      AboveThresholds (successiveThresholds N
        (separationParameter (profileStep_pos hε))) (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (profileMinWeight ε : ℝ) ≤ Real.log (q i : ℝ) ∧
        p i ≠ 0 ∧ Nat.Coprime (p i).natAbs (q i)) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t^4)) - (p i : ℝ)/(q i : ℝ)| ≤
        ((∏ r ∈ S, r ^ (p i).natAbs.factorization r : ℕ) : ℝ) *
          ((∏ r ∈ S, r ^ (q i).factorization r : ℕ) : ℝ) * (q i : ℝ)^(-(2+(ε : ℝ))))

/-- A single proof for any denominator cap D ≥ k. The fixed-profile part follows
SiegelLandauProfiles.lean, with the rounded values supplied by the decoder. -/
theorem omega_signed_of_capacity (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) (N D : ℕ)
    (hD : binResolution S ε ≤ D)
    (hN : (tupleLength (profileStep ε) - 1) * (2 * binResolution S ε + D + 1)^S.card < N) :
    ExcludesProfileTuple S ε hε N := by
  classical
  rintro ⟨p,q,_,hT,hheight,herr⟩
  let η : ℝ := (min ε 1 : ℚ)
  let ε' := profileStep ε
  let hε' : 0 < ε' := profileStep_pos hε
  let k := binResolution S ε
  let m := tupleLength ε'
  have hk : 0 < k := by unfold k binResolution; omega
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hη : 0 < η := Rat.cast_pos.mpr (lt_min hε (by norm_num))
  have hη₁ : η ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (min_le_right ε 1)
    simpa only [Rat.cast_one] using h
  have hηε : η ≤ (ε : ℝ) := (Rat.cast_le (K := ℝ)).mpr (min_le_left _ _)
  have hη' : ((min ε' 1 : ℚ) : ℝ) = η / 2 := by
    have he : ε' ≤ 1 := by
      unfold ε' profileStep
      have h : min ε 1 ≤ 1 := min_le_right _ _
      linarith
    rw [min_eq_left he]
    simp [ε', profileStep, η]
  have hq₁ (i) : 1 < (q i : ℝ) := by exact_mod_cast (show 1 < q i by have := (hheight i).1; omega)
  have hlog (i) : 0 < Real.log (q i : ℝ) := Real.log_pos (hq₁ i)
  have he (i) : |Lemniscate.Omega - (p i : ℝ)/q i| ≤
      (smoothPart S (p i).natAbs : ℝ) * (smoothPart S (q i) : ℝ) * (q i : ℝ)^(-(2+(ε : ℝ))) := by
    rw [smoothPart_eq_prod, smoothPart_eq_prod]
    exact herr i
  have hsize (i) := numerator_height hε S (p i) (q i)
    (hheight i).2.2.1 (hheight i).1 (hheight i).2.1 (he i)
  let height (i : Fin N) (s : Bool) :=
    if s then (p i).natAbs else q i
  let rate (i : Fin N) (r : ℕ) (s : Bool) :=
    valuationWeight r (height i s) / Real.log (q i : ℝ)
  have hh (i) (s : Bool) : 0 < height i s := by
    cases s
    · exact (by have := (hheight i).1; omega : 0 < q i)
    · exact Int.natAbs_pos.mpr (hheight i).2.2.1
  have hrate (i) (r : ℕ) (s : Bool) : 0 ≤ rate i r s ∧ rate i r s ≤ 2 := by
    refine ⟨div_nonneg (rate_nonneg _ _) (hlog i).le, (div_le_iff₀ (hlog i)).2 ?_⟩
    have h := rate_le_log r _ (hh i s)
    cases s
    · exact h.trans (by change Real.log (q i : ℝ) ≤ _; linarith [hlog i])
    · apply h.trans
      have h' := Real.log_le_log (show 0 < ((p i).natAbs : ℝ) by exact_mod_cast hh i true) (hsize i).1
      simpa only [height, ite_true, Real.log_pow, Nat.cast_ofNat] using h'
  -- Round first. Coprimality applies to the input integers at every index.
  have hpBin (i) (r) : floorRate k r (p i).natAbs (q i) ≤ 2*k := by
    apply Nat.floor_le_of_le
    push_cast
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hrate i r true).2 hkR.le
  have hqBin (i) (r) : floorRate k r (q i) (q i) ≤ D :=
    (denominator_floor_le k r (q i) (hq₁ i)).trans hD
  have hdBin (i) (r) := floorRate_disjoint k r (p i).natAbs (q i) (hheight i).2.2.2
  let B := ↥S → Fin (2*k + D + 1)
  let color (i : Fin N) : B := fun r =>
    encodePair k D _ (floorRate k r (q i) (q i)) (hpBin i r)
  have hcard : Fintype.card B = (2*k + D + 1)^S.card := by simp [B]
  obtain ⟨e,c,hc⟩ := ordered_fiber (m := m) (by rw [hcard]; exact hN) color
  let P := S.filter Nat.Prime
  let a (s : Bool) (r : ℕ) : ℝ :=
    if hr : r ∈ S then (decodePair D (c ⟨r,hr⟩).val s : ℝ) / k else 0
  have ha0 (s r) : 0 ≤ a s r := by
    unfold a
    split <;> positivity
  have hround (i : Fin m) (s : Bool) (r : ℕ) (hr : r ∈ P) :
      a s r ≤ rate (e i) r s ∧ rate (e i) r s < a s r + 1/(k : ℝ) := by
    have hm := (Finset.mem_filter.mp hr).1
    have hd : decodePair D (c ⟨r,hm⟩).val s = ⌊(k : ℝ) * rate (e i) r s⌋₊ := by
      rw [← hc i]
      have h := decode_encodePair (hpBin (e i) r) (hqBin (e i) r) (hdBin (e i) r) s
      cases s <;> exact h
    simpa only [a, dite_eq_left hm, hd] using rounded_rate hk (hrate (e i) r s).1
  let Pq := P.filter (fun r => 0 < a false r)
  let Pp := P.filter (fun r => 0 < a true r)
  let z : Fin m := ⟨0, by unfold m; exact tupleLength_pos ε'⟩
  have hdisj : Disjoint Pq Pp := by
    apply Finset.disjoint_left.mpr
    intro r hq' hp'
    obtain ⟨hP,hq'⟩ := Finset.mem_filter.mp hq'
    have hp' := (Finset.mem_filter.mp hp').2
    have hm := (Finset.mem_filter.mp hP).1
    rcases decodePair_disjoint D (c ⟨r,hm⟩).val with hz | hz
    · simp [a, hm, hz] at hp'
    · simp [a, hm, hz] at hq'
  let A (r : ℕ) : ℝ := if r ∈ Pq then a false r else a true r
  let Uq := ∑ r ∈ P, a false r
  let Up := ∑ r ∈ P, a true r
  let U := Uq + Up
  have hPq (r) (hr : r ∈ Pq) : A r = a false r := ite_eq_left hr
  have hPp (r) (hr : r ∈ Pp) : A r = a true r :=
    ite_eq_right (fun h => Finset.disjoint_left.mp hdisj h hr)
  have filtered_sum (s : Bool) :
      ∑ r ∈ P.filter (fun r => 0 < a s r), a s r = ∑ r ∈ P, a s r := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split <;> linarith [ha0 s r]
  have hAs : (∑ r ∈ Pq, A r) + ∑ r ∈ Pp, A r = U := by
    unfold U Uq Up
    rw [Finset.sum_congr rfl hPq, Finset.sum_congr rfl hPp]
    exact congrArg₂ (· + ·) (filtered_sum false) (filtered_sum true)
  have hsum (i : Fin m) (s : Bool) :
      (∑ r ∈ P, rate (e i) r s) =
        Real.log (smoothPart S (height (e i) s) : ℝ) / Real.log (q (e i) : ℝ) := by
    rw [log_smooth, Finset.sum_div]
  have hroundSum (i : Fin m) (s : Bool) :
      (∑ r ∈ P, a s r) ≤ ∑ r ∈ P, rate (e i) r s ∧
      (∑ r ∈ P, rate (e i) r s) ≤ (∑ r ∈ P, a s r) + (P.card : ℝ)/k := by
    refine ⟨Finset.sum_le_sum fun r hr => (hround i s r hr).1, ?_⟩
    have h := Finset.sum_le_sum (s := P) (fun r hr => (hround i s r hr).2.le)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] using h
  have hU₃ : U ≤ 3 := by
    have hqRate : (∑ r ∈ P, rate (e z) r false) ≤ 1 := by
      rw [hsum, div_le_iff₀ (hlog (e z)), one_mul]
      exact log_smooth_le _ _ (hh (e z) false)
    have hpRate : (∑ r ∈ P, rate (e z) r true) ≤ 2 := by
      rw [hsum, div_le_iff₀ (hlog (e z))]
      have h := (log_smooth_le S _ (hh (e z) true)).trans
        (Real.log_le_log (show 0 < ((p (e z)).natAbs : ℝ) by exact_mod_cast hh (e z) true)
          (hsize (e z)).1)
      simpa only [height, ite_true, Real.log_pow, Nat.cast_ofNat] using h
    have h := add_le_add ((hroundSum z false).1.trans hqRate) ((hroundSum z true).1.trans hpRate)
    norm_num at h
    exact h
  have hbin : 2 * (P.card : ℝ)/k ≤ η/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((8*(S.card+1 : ℚ))/min ε 1))
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] at h
    have h' := (div_le_iff₀ hη).mp h
    have hk' : (⌈(8*(S.card+1 : ℚ))/min ε 1⌉₊ : ℝ) ≤ k := by
      unfold k binResolution
      exact_mod_cast Nat.le_succ _
    have hP : (P.card : ℝ) ≤ S.card := by exact_mod_cast (Finset.card_filter_le _ _)
    apply (div_le_iff₀ hkR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hk' hη.le]
  let ν := max 0 (2 + η/2 - U)
  have hν : 0 ≤ ν := le_max_left _ _
  have heff : 2 + ((min ε' 1 : ℚ) : ℝ) ≤ ν + U := by
    rw [hη']
    have h : 2 + η/2 - U ≤ ν := le_max_right _ _
    linarith
  have hcap : ν + U ≤ 3 := by
    dsimp only [ν]
    rcases le_total (2 + η/2 - U) 0 with h | h
    · rw [max_eq_left h, zero_add]
      exact hU₃
    · rw [max_eq_right h]
      linarith
  have hνerr (i : Fin m) : |Lemniscate.Omega - (p (e i) : ℝ)/q (e i)| ≤
      (q (e i) : ℝ)^(-ν) := by
    rcases le_total (2 + η/2 - U) 0 with h | h
    · simpa only [ν,max_eq_left h,neg_zero,Real.rpow_zero] using (hsize (e i)).2
    · have hqsum := (hroundSum i false).2
      have hpsum := (hroundSum i true).2
      rw [hsum] at hqsum hpsum
      dsimp [height] at hqsum hpsum
      have hs : Real.log (smoothPart S (p (e i)).natAbs : ℝ) +
          Real.log (smoothPart S (q (e i)) : ℝ) ≤ (U + η/2) * Real.log (q (e i) : ℝ) := by
        have hs := add_le_add hpsum hqsum
        rw [← add_div] at hs
        apply (div_le_iff₀ (hlog (e i))).mp
        change _ ≤ (Up + (P.card : ℝ) / k) + (Uq + (P.card : ℝ) / k) at hs
        have heq : (Up + (P.card : ℝ) / k) + (Uq + (P.card : ℝ) / k) =
            U + 2 * (P.card : ℝ) / k := by dsimp only [U]; ring
        rw [heq] at hs
        exact hs.trans (add_le_add le_rfl hbin)
      apply (he (e i)).trans ((exp_error_bound S _ _ _ _ (hq₁ (e i)) hs).trans _)
      apply Real.rpow_le_rpow_of_exponent_le (hq₁ (e i)).le
      change _ ≤ -max 0 (2 + η/2 - U)
      rw [max_eq_right h]
      linarith
  have hT' : AboveThresholds (successiveThresholds m (separationParameter hε'))
      (rationalLogWeights (q ∘ e)) :=
    thresholds_subtuple (Nat.cast_nonneg _) e hT
  refine fixed_profile_impossible hε' Pq Pp A hdisj ?_ ?_ ν hν ?_ ?_
    (p ∘ e) (q ∘ e) (fun i => (hheight (e i)).2.2.1) (fun i => (hheight (e i)).1)
    hT' ?_ hνerr ?_ ?_
  · intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  · intro r _
    unfold A
    split <;> exact ha0 _ _
  · simpa only [hAs] using heff
  · simpa only [hAs] using hcap
  · intro i
    apply le_trans _ ((hheight (e i)).2.1.trans (Nat.le_ceil _))
    exact_mod_cast (show minWeight (profileStep ε) ≤ profileMinWeight ε by unfold profileMinWeight; omega)
  · intro r hr i
    rw [hPq r hr]
    exact (le_div_iff₀ (hlog (e i))).mp (hround i false r (Finset.mem_filter.mp hr).1).1
  · intro r hr i
    rw [hPp r hr]
    exact (le_div_iff₀ (hlog (e i))).mp (hround i true r (Finset.mem_filter.mp hr).1).1

/-- Attaining the first gate always exceeds the capacity of short fibers. -/
theorem SiegelLandau.first_gate {m b : ℕ} (hm : 0 < m) (hb : 0 < b) :
    (m - 1) * b < m * b :=
  Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hm Nat.one_pos) hb

/-- First gate with 4k + 1 colors per member of S. -/
theorem omega_siegel_landau_twosided_finite_S_symmetric (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε (tupleLength (profileStep ε) * symmetricBinCount S ε) := by
  apply omega_signed_of_capacity S ε hε _ (2 * binResolution S ε) (by omega)
  rw [show 2 * binResolution S ε + (2 * binResolution S ε) + 1 = 4 * binResolution S ε + 1 by omega]
  exact first_gate (tupleLength_pos _) (by positivity)

/-- Sharp fiber gate with 4k + 1 colors per member of S. -/
theorem omega_siegel_landau_twosided_finite_S_symmetric_sharp (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε (symmetricTupleLength S ε) := by
  apply omega_signed_of_capacity S ε hε _ (2 * binResolution S ε) (by omega)
  rw [show 2 * binResolution S ε + (2 * binResolution S ε) + 1 = 4 * binResolution S ε + 1 by omega]
  exact Nat.lt_succ_self _

/-- First gate with 3k + 1 colors per member of S. -/
theorem omega_siegel_landau_twosided_finite_S_signed (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε (tupleLength (profileStep ε) * signedBinCount S ε) := by
  apply omega_signed_of_capacity S ε hε _ (binResolution S ε) (by omega)
  rw [show 2 * binResolution S ε + (binResolution S ε) + 1 = 3 * binResolution S ε + 1 by omega]
  exact first_gate (tupleLength_pos _) (by positivity)

/-- Sharp fiber gate with 3k + 1 colors per member of S. -/
theorem omega_siegel_landau_twosided_finite_S_signed_sharp (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ¬ ∃ (p : Fin (signedTupleLength S ε) → ℤ) (q : Fin (signedTupleLength S ε) → ℕ),
      Function.Injective (fun i => (p i : ℝ)/(q i : ℝ)) ∧
      AboveThresholds (successiveThresholds (signedTupleLength S ε)
        (separationParameter (profileStep_pos hε))) (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (profileMinWeight ε : ℝ) ≤ Real.log (q i : ℝ) ∧
        p i ≠ 0 ∧ Nat.Coprime (p i).natAbs (q i)) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t^4)) - (p i : ℝ)/(q i : ℝ)| ≤
        ((∏ r ∈ S, r ^ (p i).natAbs.factorization r : ℕ) : ℝ) *
          ((∏ r ∈ S, r ^ (q i).factorization r : ℕ) : ℝ) * (q i : ℝ)^(-(2+(ε : ℝ)))) := by
  apply omega_signed_of_capacity S ε hε _ (binResolution S ε) (by omega)
  rw [show 2 * binResolution S ε + (binResolution S ε) + 1 = 3 * binResolution S ε + 1 by omega]
  exact Nat.lt_succ_self _

namespace SiegelLandau

theorem empty_control (ε : ℚ) :
    binCount ∅ ε = 1 ∧ symmetricBinCount ∅ ε = 1 ∧ signedBinCount ∅ ε = 1 ∧
    profileTupleLength ∅ ε = tupleLength (profileStep ε) ∧
    symmetricTupleLength ∅ ε = tupleLength (profileStep ε) ∧
    signedTupleLength ∅ ε = tupleLength (profileStep ε) := by
  simp [profileTupleLength, symmetricTupleLength, signedTupleLength, binCount,
    symmetricBinCount, signedBinCount, Nat.sub_add_cancel (tupleLength_pos (profileStep ε))]

theorem singleton_two_control :
    binResolution {2} 1 = 17 ∧ binCount {2} 1 = 1225 ∧
    symmetricBinCount {2} 1 = 69 ∧ signedBinCount {2} 1 = 52 := by
  norm_num [binCount, symmetricBinCount, signedBinCount, binResolution]

/-- Even 0 and 1 are harmless. Both floors vanish and the product equals one. -/
theorem nonprime_control (S : Finset ℕ) (hn : ∀ r ∈ S, ¬ Nat.Prime r) (k p q : ℕ) :
    (∀ r ∈ S, floorRate k r p q = 0 ∧ floorRate k r q q = 0) ∧
    (∀ n : ℕ, (∏ r ∈ S, r ^ n.factorization r) = 1) := by
  refine ⟨fun r hr => ⟨floorRate_nonprime _ _ _ _ (hn r hr),
    floorRate_nonprime _ _ _ _ (hn r hr)⟩, fun n => ?_⟩
  exact Finset.prod_eq_one fun r hr => by
    rw [Nat.factorization_eq_zero_of_not_prime n (hn r hr), pow_zero]

/-- A positive rate below the mesh and a zero rate share the neutral code. -/
theorem small_rate_control (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 < x) (hx' : x < 1 / k) :
    0 < (k : ℝ) * x ∧ ⌊(k : ℝ) * x⌋₊ = 0 ∧
    (encodePair k k 0 ⌊(k : ℝ) * x⌋₊ (Nat.zero_le _)).val = k ∧
    decodePair k k true = 0 ∧ decodePair k k false = 0 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hz : ⌊(k : ℝ) * x⌋₊ = 0 := Nat.floor_eq_zero.mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ hk').mp hx')
  exact ⟨mul_pos hk' hx, hz, by simp [encodePair, hz], by simp [decodePair], by simp [decodePair]⟩

/-- Without disjointness a positive pair collides with the origin. -/
theorem collision_control :
    encodePair 1 1 1 1 (by decide) = encodePair 1 1 0 0 (by decide) ∧
    decodePair 1 (encodePair 1 1 1 1 (by decide)).val true ≠ 1 := by
  decide

end SiegelLandau

/-- With no primes, the two products are identically one. The empty-set result
therefore rules out a tuple of length m even when the supplied S is large. -/
theorem omega_signed_nonprime (S : Finset ℕ) (hn : ∀ r ∈ S, ¬ Nat.Prime r)
    (ε : ℚ) (hε : 0 < ε) :
    ExcludesProfileTuple S ε hε (tupleLength (profileStep ε)) := by
  have h : ExcludesProfileTuple ∅ ε hε (signedTupleLength ∅ ε) :=
    omega_siegel_landau_twosided_finite_S_signed_sharp ∅ ε hε
  rw [(empty_control ε).2.2.2.2.2] at h
  have hp := (nonprime_control S hn 0 0 0).2
  simpa only [ExcludesProfileTuple, Finset.prod_empty, hp] using h

end LemniscateDyadic
