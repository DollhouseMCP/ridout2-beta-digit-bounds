-- Adapted from ArctanPartlySmooth/FinitePrimes.lean at 97c7f2f.
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LemniscateDyadic.FinitePrimes

open Filter
open scoped BigOperators

/-- Logarithmic contribution of a single rational prime to an integer. -/
noncomputable def valuationWeight (b n : ℕ) : ℝ := (n.factorization b : ℝ) * Real.log (b : ℝ)

/-- The product of the full prime powers of `q` belonging to `S`. -/
def smoothPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  ∏ p ∈ S.filter Nat.Prime, p ^ q.factorization p

private def cofactorPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  q / smoothPart S q

def FixedBaseLowerBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)|

/-- Finite-prime partly smooth lower bound for `x`.
For any finite set `S`, `0 ≤ δ ≤ 1`, and `ν > 1 + δ`, all sufficiently large `q` with
`c_S(q) ≤ q^δ` and all `p : ℤ` (including unreduced fractions) satisfy `|x - p / q| > q ^ (-ν)`. -/
private def FinitePrimeLowerBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ δ → ∀ p : ℤ,
      (q : ℝ) ^ (-ν) < |x - (p : ℝ) / q|

/-- Uniform denominator Ridout bound. For every finite set `S` and `ε > 0`,
`|x - p / q| > s_S(q) * q ^ (-(2 + ε))` for all sufficiently large `q` and all `p : ℤ`. -/
def DenominatorRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|

theorem smoothPart_eq_prod (S : Finset ℕ) (q : ℕ) :
    smoothPart S q = ∏ p ∈ S, p ^ q.factorization p := by
  unfold smoothPart
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hp' : ¬ Nat.Prime p := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
  simp [Nat.factorization_eq_zero_of_not_prime q hp']

theorem smoothPart_pos (S : Finset ℕ) (q : ℕ) : 0 < smoothPart S q := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

theorem smoothPart_dvd (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) : smoothPart S q ∣ q := by
  have hsplit : smoothPart S q =
      ∏ p ∈ (S.filter Nat.Prime) ∩ q.primeFactors, p ^ q.factorization p := by
    unfold smoothPart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hnotmem : p ∉ q.primeFactors := fun hqmem => hnot (Finset.mem_inter.mpr ⟨hp, hqmem⟩)
    have hz : q.factorization p = 0 := by
      by_contra hne
      exact hnotmem (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    simp [hz]
  rw [hsplit]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

private theorem cofactorPart_mul_smoothPart (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) :
    cofactorPart S q * smoothPart S q = q :=
  Nat.div_mul_cancel (smoothPart_dvd S hq)

private theorem cofactorPart_pos (S : Finset ℕ) {q : ℕ} (hq : 0 < q) : 0 < cofactorPart S q := by
  by_contra h
  have h0 : cofactorPart S q = 0 := by omega
  have heq := cofactorPart_mul_smoothPart S hq.ne'
  rw [h0, zero_mul] at heq
  omega

private theorem cofactorPart_le_self (S : Finset ℕ) (q : ℕ) : cofactorPart S q ≤ q :=
  Nat.div_le_self q _

theorem smoothPart_eq_self_of_primeFactors_subset {S : Finset ℕ} {q : ℕ}
    (hq : 0 < q) (hsub : q.primeFactors ⊆ S) : smoothPart S q = q := by
  unfold smoothPart
  have hsub' : q.primeFactors ⊆ S.filter Nat.Prime := fun p hp =>
    Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq.ne']
  symm
  apply Finset.prod_subset hsub'
  intro p _ hnot
  have hz : q.factorization p = 0 := by
    by_contra hne
    exact hnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
  simp [hz]

/-- A common exponential scale covers a product of arbitrary powers of a finite
set of generators `≥ 2`, at a cost of at most one extra power of each generator. -/
theorem covering {S : Finset ℕ} (ha : ∀ i ∈ S, 2 ≤ i) (e : ℕ → ℕ) {K : ℕ} (hK : 0 < K) :
    let q := ∏ i ∈ S, i ^ e i
    let P := ∏ i ∈ S, i
    let L := ∑ i ∈ S, e i
    let m := L / K + 1
    ∃ B : ℕ, 0 < B ∧ B ≤ P ^ K ∧ q ∣ B ^ m ∧ B ^ m ≤ q * P ^ m ∧ 2 ^ L ≤ q := by
  dsimp only
  let L := ∑ i ∈ S, e i
  let m := L / K + 1
  let f (i : ℕ) := e i / m + 1
  have hm : 0 < m := Nat.succ_pos _
  have hf1 (i : ℕ) : e i ≤ f i * m := by
    simpa only [f, Nat.mul_comm m] using (Nat.lt_mul_div_succ (e i) hm).le
  have hf2 (i : ℕ) : f i * m ≤ e i + m := by
    dsimp [f]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨∏ i ∈ S, i ^ f i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun i hi => pow_pos (by have := ha i hi; omega) _)
  · rw [← Finset.prod_pow]
    apply Finset.prod_le_prod
    intro i hi
    apply Nat.pow_le_pow_right (by have := ha i hi; omega)
    have he : e i ≤ L := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hlt : e i < K * m := he.trans_lt (Nat.lt_mul_div_succ L hK)
    exact (Nat.div_lt_iff_lt_mul hm).mpr hlt
  · rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [← pow_mul]
    exact Nat.pow_dvd_pow _ (hf1 i)
  · rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by have := ha i hi; omega) (hf2 i)
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i hi => Nat.pow_le_pow_left (ha i hi) _)

private theorem uniform_fixedBase_lower_bound {x : ℝ}
    (hfb : ∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b)
    (R : ℕ) {δ ν : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hν : 1 + δ < ν) :
    ∃ Q : ℕ, ∀ B : ℕ, 2 ≤ B → B ≤ R → ∀ c m : ℕ, 1 ≤ c → Q ≤ c * B ^ m →
      (c : ℝ) ≤ ((c * B ^ m : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * B ^ m : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / ((c * B ^ m : ℕ) : ℝ)| := by
  classical
  let Qof : ℕ → ℕ := fun B =>
    if hB : 2 ≤ B then (hfb B hB δ ν hδ0 hδ1 hν).choose else 0
  refine ⟨(Finset.range (R + 1)).sup Qof, fun B hB hBR c m hc hQ hco p => ?_⟩
  have hmem : B ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
  have hle : Qof B ≤ (Finset.range (R + 1)).sup Qof := Finset.le_sup hmem
  have hQB : (hfb B hB δ ν hδ0 hδ1 hν).choose ≤ c * B ^ m := by
    have : Qof B = (hfb B hB δ ν hδ0 hδ1 hν).choose := by simp [Qof, hB]
    omega
  exact (hfb B hB δ ν hδ0 hδ1 hν).choose_spec c m hc hQB hco p

/-- Fixed-base partly smooth bounds for every base `b ≥ 2` give a finite-prime bound. -/
private theorem finitePrime_of_fixedBase {x : ℝ}
    (hfb : ∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b) : FinitePrimeLowerBound x := by
  intro S δ ν hδ0 hδ1 hν
  by_cases hδeq : δ = 1
  · subst hδeq
    obtain ⟨Q, hQ⟩ := hfb 2 le_rfl 1 ν (by norm_num) le_rfl hν
    refine ⟨max Q 1, fun q hq _ p => ?_⟩
    have hq1 : 1 ≤ q := le_trans (le_max_right _ _) hq
    have hqQ : Q ≤ q * 2 ^ 0 := by simpa using le_trans (le_max_left _ _) hq
    have hco : (q : ℝ) ≤ ((q * 2 ^ 0 : ℕ) : ℝ) ^ (1 : ℝ) := by simp
    simpa using hQ q 0 hq1 hqQ hco p
  · have hδlt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
    let S' := S.filter Nat.Prime
    have hS' : ∀ r ∈ S', 2 ≤ r := fun r hr => (Finset.mem_filter.mp hr).2.two_le
    let P := ∏ r ∈ S', r
    have hPpos : 0 < P := Finset.prod_pos fun r hr => by have := hS' r hr; omega
    have hPR : (0 : ℝ) < P := by exact_mod_cast hPpos
    have hP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hPpos)
    let ν₀ := (1 + δ + ν) / 2
    have hν₀ : 1 + δ < ν₀ := by dsimp [ν₀]; linarith
    have hν₀_pos : 0 < ν₀ := by linarith
    let κ := (ν - ν₀) / (2 * ν₀)
    have hκ : 0 < κ := div_pos (by dsimp [ν₀]; linarith) (by positivity)
    have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨K, htK⟩ := exists_nat_gt (Real.log (P : ℝ) / (κ * Real.log 2))
    have hK0 : 0 < (K : ℝ) := (div_nonneg hP0 (mul_pos hκ htwo).le).trans_lt htK
    have hK : 0 < K := by exact_mod_cast hK0
    have hcK := (div_lt_iff₀ (mul_pos hκ htwo)).mp htK
    let R := P ^ K
    obtain ⟨Q₀, hQ₀⟩ := uniform_fixedBase_lower_bound hfb R hδ0 hδ1 hν₀
    obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (Real.log (P : ℝ) / κ)))
    refine ⟨max (max Q₀ Q₁) 2, fun q hq hco p => ?_⟩
    have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
    have hqQ₀ : Q₀ ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hq)
    have hqQ₁ : Q₁ ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hq)
    have hqpos : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hq1R : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    let s := smoothPart S q
    let c := cofactorPart S q
    have hqeq : c * s = q := cofactorPart_mul_smoothPart S hqpos.ne'
    have hcpos : 0 < c := cofactorPart_pos S hqpos
    have hspos : 0 < s := smoothPart_pos S q
    have hs2 : 2 ≤ s := by
      by_contra! hs1
      have hseq : s = 1 := by omega
      rw [hseq, mul_one] at hqeq
      have hqle : (q : ℝ) ≤ (q : ℝ) ^ δ := by simpa [c, hqeq] using hco
      have hlt : (q : ℝ) ^ δ < (q : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1R hδlt
      rw [Real.rpow_one] at hlt
      linarith
    let L := ∑ r ∈ S', q.factorization r
    let m := L / K + 1
    obtain ⟨B, hB0, hBR, hdiv, hupper, hlower⟩ := covering hS' q.factorization hK
    change s ∣ B ^ m at hdiv
    change B ≤ R at hBR
    change B ^ m ≤ s * P ^ m at hupper
    change 2 ^ L ≤ s at hlower
    have hBm0 : 0 < B ^ m := pow_pos hB0 m
    have hsBm : s ≤ B ^ m := Nat.le_of_dvd hBm0 hdiv
    have hB2 : 2 ≤ B := by
      by_contra! hB1
      have hBeq : B = 1 := by omega
      rw [hBeq, one_pow] at hsBm
      omega
    obtain ⟨d, hd⟩ := hdiv
    have hd0 : 0 < d := by
      by_contra! hz
      have hdeq : d = 0 := by omega
      rw [hdeq, mul_zero] at hd
      omega
    let q' := c * B ^ m
    have hq'eq : q' = q * d := by
      dsimp only [q']
      rw [hd, ← mul_assoc, hqeq]
    have hqq' : q ≤ q' := by
      rw [hq'eq]
      exact Nat.le_mul_of_pos_right q hd0
    have hq'pos : 0 < q' := lt_of_lt_of_le hqpos hqq'
    have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'pos
    have hq'upper : q' ≤ q * P ^ m := by
      calc q' = c * B ^ m := rfl
        _ ≤ c * (s * P ^ m) := Nat.mul_le_mul_left c hupper
        _ = (c * s) * P ^ m := by ring
        _ = q * P ^ m := by rw [hqeq]
    have h2Lq : 2 ^ L ≤ q := hlower.trans (by
      rw [← hqeq]
      exact Nat.le_mul_of_pos_left s hcpos)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ L)
      (show (2 : ℝ) ^ L ≤ q by exact_mod_cast h2Lq)
    rw [Real.log_pow] at hl
    have hu := Real.log_le_log hq'R
      (show (q' : ℝ) ≤ (q : ℝ) * (P : ℝ) ^ m by exact_mod_cast hq'upper)
    rw [Real.log_mul hqR.ne' (pow_pos hPR m).ne', Real.log_pow] at hu
    have hmK : ((L / K : ℕ) : ℝ) * K ≤ L := by exact_mod_cast Nat.div_mul_le_self L K
    have hcP : Real.log (P : ℝ) ≤ (K : ℝ) * (κ * Real.log 2) := hcK.le
    have hcost := mul_le_mul_of_nonneg_left hcP (Nat.cast_nonneg (L / K))
    have hscale := mul_le_mul_of_nonneg_right hmK (mul_pos hκ htwo).le
    have hscale' := mul_le_mul_of_nonneg_left hl hκ.le
    have hlogq : Real.log (P : ℝ) / κ ≤ Real.log (q : ℝ) := hQ₁ q hqQ₁
    have hadd : Real.log (P : ℝ) ≤ Real.log (q : ℝ) * κ := (div_le_iff₀ hκ).mp hlogq
    -- The extra powers cost at most a factor q ^ (2 * κ) in the written denominator.
    have hu' : Real.log (q' : ℝ) ≤ (1 + 2 * κ) * Real.log (q : ℝ) := by
      change _ ≤ _ + ((L / K + 1 : ℕ) : ℝ) * _ at hu
      push_cast at hu
      nlinarith only [hu, hcost, hscale, hscale', hadd]
    have hνeq : ν₀ * (1 + 2 * κ) = ν := by
      dsimp only [κ]
      field_simp [hν₀_pos.ne']
      ring
    have hExp : (q : ℝ) ^ (-ν) ≤ (q' : ℝ) ^ (-ν₀) := by
      rw [Real.rpow_def_of_pos hqR, Real.rpow_def_of_pos hq'R, Real.exp_le_exp]
      have hh := mul_le_mul_of_nonneg_left hu' hν₀_pos.le
      rw [← mul_assoc, hνeq] at hh
      linarith
    have hco' : (c : ℝ) ≤ (q' : ℝ) ^ δ :=
      hco.trans (Real.rpow_le_rpow hqR.le (by exact_mod_cast hqq') hδ0)
    have hfinal := hQ₀ B hB2 hBR c m hcpos (hqQ₀.trans hqq') hco' (p * (d : ℤ))
    have hdR : (d : ℝ) ≠ 0 := (show (0 : ℝ) < d by exact_mod_cast hd0).ne'
    have hqRne : (q : ℝ) ≠ 0 := hqR.ne'
    have hfrac : ((p * (d : ℤ) : ℤ) : ℝ) / (q' : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [hq'eq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      field_simp [hqRne, hdR]
    calc (q : ℝ) ^ (-ν) ≤ (q' : ℝ) ^ (-ν₀) := hExp
      _ < |x - ((p * (d : ℤ) : ℤ) : ℝ) / (q' : ℝ)| := hfinal
      _ = |x - (p : ℝ) / (q : ℝ)| := by rw [hfrac]

/-! ## Uniformity in the cofactor exponent -/

/-- A finite `ε`-grid over `[0, 1]` gives the weighted bound for all large denominators. -/
private theorem denominatorRidout_of_finitePrime {x : ℝ} (hx : FinitePrimeLowerBound x) :
    DenominatorRidoutBound x := by
  classical
  intro S ε hε
  obtain ⟨M, hMgt⟩ := exists_nat_gt (2 / ε)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos (by norm_num) hε) hMgt
    exact_mod_cast this
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hstep : 1 / (M : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hMR (by norm_num)]
    have h1 := (div_lt_iff₀ hε).mp hMgt
    linarith
  let δ : ℕ → ℝ := fun k => (k : ℝ) / (M : ℝ)
  let Qof : ℕ → ℕ := fun k =>
    if hk : k ≤ M then
      (hx S (δ k) (1 + δ k + ε / 2)
        (div_nonneg (Nat.cast_nonneg k) hMR.le)
        ((div_le_one hMR).mpr (by exact_mod_cast hk))
        (by linarith)).choose
    else 0
  refine ⟨max ((Finset.range (M + 1)).sup Qof) 2, le_max_right _ _, fun q hq p => ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
  have hqSup : (Finset.range (M + 1)).sup Qof ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hcpos : (0 : ℝ) < cofactorPart S q := by exact_mod_cast cofactorPart_pos S hqpos
  have hc1 : (1 : ℝ) ≤ cofactorPart S q := by exact_mod_cast cofactorPart_pos S hqpos
  have hcq : (cofactorPart S q : ℝ) ≤ (q : ℝ) := by exact_mod_cast cofactorPart_le_self S q
  let α : ℝ := Real.log (cofactorPart S q : ℝ) / Real.log (q : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg hc1) hlogq.le
  have hα1 : α ≤ 1 := (div_le_one hlogq).mpr (Real.log_le_log hcpos hcq)
  let k : ℕ := ⌈α * (M : ℝ)⌉₊
  have hkM : k ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hα_le : α ≤ δ k := by
    dsimp only [δ, k]
    exact (le_div_iff₀ hMR).mpr (Nat.le_ceil _)
  have hδ_lt : δ k < α + ε / 2 := by
    have hlt : (k : ℝ) < α * (M : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hα0 hMR.le)
    have hdiv : (k : ℝ) / (M : ℝ) < α + 1 / (M : ℝ) := by
      rw [div_lt_iff₀ hMR]
      have : (α + 1 / (M : ℝ)) * (M : ℝ) = α * (M : ℝ) + 1 := by
        field_simp [hMR.ne']
      linarith
    linarith [hstep]
  have hco : (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ (δ k) := by
    rw [Real.rpow_def_of_pos hqR]
    have hlogc : Real.log (cofactorPart S q : ℝ) ≤ Real.log (q : ℝ) * δ k := by
      have := (div_le_iff₀ hlogq).mp hα_le
      linarith
    calc (cofactorPart S q : ℝ) = Real.exp (Real.log (cofactorPart S q : ℝ)) :=
          (Real.exp_log hcpos).symm
      _ ≤ Real.exp (Real.log (q : ℝ) * δ k) := Real.exp_le_exp.mpr hlogc
  have hQk : Qof k ≤ q := (Finset.le_sup (Finset.mem_range.mpr (by omega : k < M + 1))).trans hqSup
  have hQk' : (hx S (δ k) (1 + δ k + ε / 2)
      (div_nonneg (Nat.cast_nonneg k) hMR.le)
      ((div_le_one hMR).mpr (by exact_mod_cast hkM))
      (by linarith)).choose ≤ q := by
    have hQkeq : Qof k = (hx S (δ k) (1 + δ k + ε / 2)
      (div_nonneg (Nat.cast_nonneg k) hMR.le)
      ((div_le_one hMR).mpr (by exact_mod_cast hkM))
      (by linarith)).choose := by simp [Qof, hkM]
    rwa [hQkeq] at hQk
  have hlow := (hx S (δ k) (1 + δ k + ε / 2)
      (div_nonneg (Nat.cast_nonneg k) hMR.le)
      ((div_le_one hMR).mpr (by exact_mod_cast hkM))
      (by linarith)).choose_spec q hQk' hco p
  have hq_alpha : (q : ℝ) ^ α = (cofactorPart S q : ℝ) := by
    rw [Real.rpow_def_of_pos hqR]
    have : Real.log (q : ℝ) * α = Real.log (cofactorPart S q : ℝ) := by
      dsimp only [α]; field_simp [hlogq.ne']
    rw [this, Real.exp_log hcpos]
  have hsmooth_eq : (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) = (q : ℝ) ^ (-(1 + α + ε)) := by
    have hprod : (cofactorPart S q : ℝ) * (smoothPart S q : ℝ) = (q : ℝ) := by
      exact_mod_cast cofactorPart_mul_smoothPart S hqpos.ne'
    have hs_eq : (smoothPart S q : ℝ) = (q : ℝ) ^ (1 - α) := by
      rw [Real.rpow_sub hqR, Real.rpow_one, hq_alpha]
      exact eq_div_of_mul_eq hcpos.ne' (by linarith)
    rw [hs_eq, ← Real.rpow_add hqR]
    congr 1; ring
  have hexp_le : (q : ℝ) ^ (-(1 + α + ε)) ≤ (q : ℝ) ^ (-(1 + δ k + ε / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
  rw [hsmooth_eq]
  exact hexp_le.trans_lt hlow

/-- Inflate to a bounded family of bases, then use a finite grid in the cofactor exponent. -/
theorem denominatorRidout_of_fixedBase {x : ℝ}
    (hfb : ∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b) : DenominatorRidoutBound x :=
  denominatorRidout_of_finitePrime (finitePrime_of_fixedBase hfb)

end LemniscateDyadic.FinitePrimes
