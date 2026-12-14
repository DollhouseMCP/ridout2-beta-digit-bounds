import Ridout2
import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation
import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Combine

/-! The archimedean rows evaluate to xq − p and q. At each selected prime,
the two coordinate forms keep both smooth factors of the written pair. -/
noncomputable section
namespace Ridout2Oai

open Ridout2 Filter OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

theorem pair_height (q p : ℤ) :
    ‖(![q, p] : Fin 2 → ℤ)‖ = max |(q : ℝ)| |(p : ℝ)| := by
  rw [← Int.norm_eq_abs, ← Int.norm_eq_abs]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm ![q, p] 0) (norm_le_pi_norm ![q, p] 1)

theorem norm_at_prime (l : Nat.Primes) (z : ℤ) :
    ‖(z : PadicAlgCl l.val)‖ = ‖(z : ℚ_[l.val])‖ := by
  simpa only [map_intCast] using norm_algebraMap' (PadicAlgCl l.val) (z : ℚ_[l.val])

theorem curvePeriod_cover {x : ℝ} (hx : (x : ℂ) ∈ curvePeriodField) : TwoPlaceCover x := by
  classical
  intro T η hη
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(x : ℂ), -1; 1, 0]
  have hA : LinearIndependent ℂ A.row := by
    refine Matrix.linearIndependent_rows_of_det_ne_zero (A := A) ?_
    rw [Matrix.det_fin_two]
    simp [A]
  have hmem : ∀ i j, A i j ∈ curvePeriodField := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, hx]
  obtain ⟨U, proper, covers⟩ := integer_subspace T (Fin 2) (by simp) A (fun _ => 1)
    hA (fun _ => Matrix.linearIndependent_rows_iff_isUnit.mpr isUnit_one) hmem
    (by
      intro l i j
      rw [Matrix.one_apply]
      split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero) η hη
  refine ⟨U, proper, ?_⟩
  intro q p hn h
  have hv : (![q, p] : Fin 2 → ℤ) ≠ 0 := by
    intro he
    exact hn.elim (fun hq => hq (congrFun he 0)) (fun hp => hp (congrFun he 1))
  have hreal : (∏ i, ‖A.mulVec (fun j => ((![q,p] j : ℤ) : ℂ)) i‖) =
      |x * q - p| * |(q : ℝ)| := by
    have he : ‖(x : ℂ) * q - p‖ = |x * q - p| := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast] using
        Complex.norm_real (x * q - p) |>.trans (Real.norm_eq_abs _)
    simp [A, Fin.prod_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ← sub_eq_add_neg, he, Complex.norm_intCast]
  have hfin : (∏ l : T, ∏ i : Fin 2,
      ‖(1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl l.val.val)).mulVec
        (fun j => ((![q,p] j : ℤ) : PadicAlgCl l.val.val)) i‖) =
      ∏ l ∈ T, (‖(q : ℚ_[l.val])‖ * ‖(p : ℚ_[l.val])‖) := by
    rw [← Finset.prod_coe_sort T]
    apply Finset.prod_congr rfl
    intro l _
    simp [Fin.prod_univ_two, norm_at_prime]
  obtain ⟨W, hW, hw⟩ := covers ![q,p] hv (by
    rw [hreal, hfin, pair_height]
    exact h)
  refine ⟨W, hW, ?_⟩
  convert hw using 1
  funext i
  fin_cases i <;> rfl

theorem curvePeriod_ridout {x : ℝ} (hx : (x : ℂ) ∈ curvePeriodField) (hi : Irrational x) :
    Ridout2.RidoutBound x :=
  ridout_of_cover hi (curvePeriod_cover hx)

/- The public subspace statement unfolds its own curve integral. The next two
lemmas give the required direction of the comparison in the upstream
ApproximationAndSubspace proof, using only public definitions. -/
theorem integral_word {A : Type} [CommRing A] [Algebra qbar A]
    (c : ℝ → Sol (algebraMap qbar ℂ) A) (l : List (List (A × A))) (t : ℝ) :
    iteratedIntegral (fun s => c s) l t = Curves.wordIntegral (Curves.pullCoeff c) l t := by
  induction l generalizing t with
  | nil => rw [iteratedIntegral, Curves.wordIntegral]
  | cons ω l ih =>
    simp only [iteratedIntegral, Curves.wordIntegral, ih]
    rfl

theorem period_inclusion : Curves.periodField ≤ curvePeriodField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨A, hA, ha, hs, c, ⟨hc, ht⟩, h₀, h₁, l, rfl⟩
  apply IntermediateField.subset_adjoin
  refine ⟨A, hA, ha, hs.toSmooth, fun s => Sol.equivAlgHom (c s), hs.rankAtStalk,
    ?_, ht, h₀, h₁, l, (integral_word c l 1).symm⟩
  exact continuousOn_pi.mp (Sol.isEmbedding.isInducing.continuousOn_iff.mp hc)

/-- A nonzero real number whose nonzero algebraic multiple exponentiates to
an algebraic number is an irrational curve period. -/
theorem exp_criterion {x : ℝ} (hx : x ≠ 0) {a : ℂ} (ha : a ∈ qbar) (hne : a ≠ 0)
    (he : Complex.exp (x * a) ∈ qbar) : (x : ℂ) ∈ curvePeriodField ∧ Irrational x := by
  constructor
  · apply period_inclusion
    simpa only [mul_div_cancel_right₀ _ hne] using
      div_mem (Curves.log_mem_periodField he) (Curves.qbar_subset_periodField ha)
  · rintro ⟨r, hr⟩
    have halg : (x : ℂ) ∈ qbar := by
      rw [← hr, Complex.ofReal_ratCast]
      exact SubfieldClass.ratCast_mem _ _
    let z : qbar := ⟨x * a, mul_mem halg ha⟩
    let b : qbar := ⟨Complex.exp (x * a), he⟩
    have hLW : LinearIndependent qbar (fun u : qbar => Complex.exp u) :=
      Exponential.ME.LindemannWeierstrass.assembled
    have hz : z = 0 := hLW.eq_of_smul_apply_eq_smul_apply 1 b z 0 one_ne_zero (by
      rw [one_smul, IntermediateField.smul_def, smul_eq_mul]
      change Complex.exp (x * a) = Complex.exp (x * a) * Complex.exp 0
      rw [Complex.exp_zero, mul_one])
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) hne (congrArg Subtype.val hz)

theorem log2_data : ((Real.log 2 : ℝ) : ℂ) ∈ curvePeriodField ∧ Irrational (Real.log 2) := by
  apply exp_criterion (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' (one_mem qbar) one_ne_zero
  rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

theorem arctan_half_data : ((Real.arctan (1 / 2) : ℝ) : ℂ) ∈ curvePeriodField ∧
    Irrational (Real.arctan (1 / 2)) := by
  have hi : Complex.I ∈ qbar :=
    mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  have htwo : (2 : ℂ) ∈ qbar := by simp
  apply exp_criterion (Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    (mul_mem htwo hi) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  let w := ((↑(1 / 2 : ℝ)) : ℂ) * Complex.I
  have hw : w ∈ qbar := by
    unfold w
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    exact mul_mem (div_mem (one_mem _) htwo) hi
  have hp : 1 + w ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [w] at hh
  have hm : 1 - w ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [w] at hh
  rw [Complex.ofReal_arctan, Complex.arctan]
  change Complex.exp (-Complex.I / 2 * Complex.log ((1 + w) / (1 - w)) *
    (2 * Complex.I)) ∈ qbar
  rw [mul_right_comm, show -Complex.I / 2 * (2 * Complex.I) = 1 by
    rw [show -Complex.I / 2 * (2 * Complex.I) = -(Complex.I * Complex.I) by ring,
      Complex.I_mul_I, neg_neg], one_mul, Complex.exp_log (div_ne_zero hp hm)]
  exact div_mem (add_mem (one_mem _) hw) (sub_mem (one_mem _) hw)

theorem pi_ridout2 : RidoutBound Real.pi :=
  curvePeriod_ridout (period_inclusion Curves.pi_mem_periodField) irrational_pi

theorem log2_ridout2 : RidoutBound (Real.log 2) :=
  curvePeriod_ridout log2_data.1 log2_data.2

theorem arctan_half_ridout2 : RidoutBound (Real.arctan (1 / 2)) :=
  curvePeriod_ridout arctan_half_data.1 arctan_half_data.2

theorem pi_two_sided_blocks_pow
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b Real.pi i s L →
      (b : ℝ) ^ L * smoothPart S (prefixDiff b Real.pi i s).natAbs * smoothPart S (b ^ s - 1) <
        (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow irrational_pi.ne_zero pi_ridout2 hb hS hε

theorem pi_two_sided_blocks_logb
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b Real.pi i s L →
      (L : ℝ) + Real.logb b (smoothPart S (prefixDiff b Real.pi i s).natAbs) +
        Real.logb b (smoothPart S (b ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb irrational_pi.ne_zero pi_ridout2 hb hS hε

theorem pi_mixed_radix_runs
    {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) {S : Finset ℕ} (hc : SmallCofactor b S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, ExtremeRun b Real.pi n L →
      Real.log ((mixedRadixProd b (n + L) : ℝ) / mixedRadixProd b n) <
        ε * Real.log (mixedRadixProd b n) :=
  mixed_radix_runs irrational_pi.ne_zero pi_ridout2 hb hc hε

theorem pi_uniform_periodic_blocks : UniformPeriodicBlockBound Real.pi :=
  uniform_periodic_of_ridout irrational_pi.ne_zero pi_ridout2

theorem pi_fixed_base_exponent_eq_one {b : ℕ} (hb : 2 ≤ b) :
    fixedBaseExponent Real.pi b = 1 :=
  fixed_base_exponent_of_ridout irrational_pi.ne_zero pi_ridout2 hb

theorem log2_two_sided_blocks_pow
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b (Real.log 2) i s L →
      (b : ℝ) ^ L * smoothPart S (prefixDiff b (Real.log 2) i s).natAbs * smoothPart S (b ^ s - 1) <
        (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow log2_data.2.ne_zero log2_ridout2 hb hS hε

theorem log2_two_sided_blocks_logb
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b (Real.log 2) i s L →
      (L : ℝ) + Real.logb b (smoothPart S (prefixDiff b (Real.log 2) i s).natAbs) +
        Real.logb b (smoothPart S (b ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb log2_data.2.ne_zero log2_ridout2 hb hS hε

theorem log2_fixed_base_exponent_eq_one {b : ℕ} (hb : 2 ≤ b) :
    fixedBaseExponent (Real.log 2) b = 1 :=
  fixed_base_exponent_of_ridout log2_data.2.ne_zero log2_ridout2 hb

theorem arctan_half_two_sided_blocks_pow
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b (Real.arctan (1 / 2)) i s L →
      (b : ℝ) ^ L * smoothPart S (prefixDiff b (Real.arctan (1 / 2)) i s).natAbs * smoothPart S (b ^ s - 1) <
        (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow arctan_half_data.2.ne_zero arctan_half_ridout2 hb hS hε

theorem arctan_half_two_sided_blocks_logb
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b (Real.arctan (1 / 2)) i s L →
      (L : ℝ) + Real.logb b (smoothPart S (prefixDiff b (Real.arctan (1 / 2)) i s).natAbs) +
        Real.logb b (smoothPart S (b ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb arctan_half_data.2.ne_zero arctan_half_ridout2 hb hS hε

theorem arctan_half_fixed_base_exponent_eq_one {b : ℕ} (hb : 2 ≤ b) :
    fixedBaseExponent (Real.arctan (1 / 2)) b = 1 :=
  fixed_base_exponent_of_ridout arctan_half_data.2.ne_zero arctan_half_ridout2 hb

end Ridout2Oai
