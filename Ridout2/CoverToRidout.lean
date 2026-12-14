-- Bound definitions and downstream estimates adapted from CM Periods Ridout
-- (Apache-2.0, see NOTICE). The subspace reduction works on written pairs.
import Ridout2.SmoothPart
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a two-dimensional cover to bounds on written fractions

The only subspace input is a proposition about two integer coordinates.
The finite places carry the identity forms and the real place has forms
xq − p and q. The cover uses the actual sup height of the written pair.
-/

noncomputable section
namespace Ridout2

open Filter

def FixedBaseLowerBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)|

def DenominatorRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|

/-- The eventual two-sided inequality for reduced rational approximants. -/
def ReducedRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |x - (p : ℝ) / q|

/-- The eventual two-sided inequality for the written rational fraction. -/
def RidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |x - (p : ℝ) / q|

/-- Both the numerator and denominator have prime support in the given set. -/
def SUnitRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) < |x - (p : ℝ) / q|

theorem twosided_rhs_le (S : Finset ℕ) (ε : ℝ) (p : ℤ) (q : ℕ)
    (hp : p ≠ 0) (hq : 0 < q) :
    (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) ≤
      |(p : ℝ) / q| * (q : ℝ) ^ (-ε) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpR : (smoothPart S p.natAbs : ℝ) ≤ |(p : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast smoothPart_le S (Int.natAbs_pos.mpr hp)
  have hsq : (smoothPart S q : ℝ) ≤ q := by exact_mod_cast smoothPart_le S hq
  calc
    _ ≤ |(p : ℝ)| * (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by gcongr
    _ = _ := by
      rw [abs_div, abs_of_pos hqR, div_eq_mul_inv, ← Real.rpow_neg_one,
        mul_assoc, mul_assoc, ← Real.rpow_add hqR]
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hqR]
      congr 2
      ring

theorem eventually_small_negative_power {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (q : ℝ) ^ (-ε) < δ := by
  exact eventually_atTop.mp
    (((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds hδ))

/-- Product on (q,p) for rows (x,−1), (1,0) at infinity and identity elsewhere. -/
def placeProduct (T : Finset Nat.Primes) (x : ℝ) (q p : ℤ) : ℝ :=
  |x * q - p| * |(q : ℝ)| * ∏ l ∈ T, (‖(q : ℚ_[l.val])‖ * ‖(p : ℚ_[l.val])‖)

/-- The two-dimensional integer subspace hypothesis, with weak threshold
and no primitivity assumption. Both coordinate axes are permitted. -/
def TwoPlaceCover (x : ℝ) : Prop :=
  ∀ T : Finset Nat.Primes, ∀ η : ℝ, 0 < η →
    ∃ U : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ q p : ℤ, (q ≠ 0 ∨ p ≠ 0) →
        placeProduct T x q p ≤ (max |(q : ℝ)| |(p : ℝ)|) ^ (-η) →
          ∃ W ∈ U, ![(q : ℚ), (p : ℚ)] ∈ W

theorem placeProduct_eq (S : Finset ℕ) (x : ℝ) {q : ℕ} {p : ℤ}
    (hq : 0 < q) (hp : p ≠ 0) :
    placeProduct (places S) x q p =
      (q : ℝ) ^ 2 * |x - (p : ℝ) / q| /
        ((smoothPart S p.natAbs : ℝ) * smoothPart S q) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : x * q - p = (x - (p : ℝ) / q) * q := by field_simp
  rw [placeProduct, Finset.prod_mul_distrib, prod_padic_int S hp,
    prod_padic_int S (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0), Int.natAbs_natCast,
    Int.cast_natCast, he, abs_mul, abs_of_pos hqR, div_eq_mul_inv _ ((_ : ℝ) * _), mul_inv_rev]
  ring

/-- Two distinct normalized vectors would span the whole plane. -/
theorem slope_unique {W : Submodule ℚ (Fin 2 → ℚ)} (hW : W ≠ ⊤) {r t : ℚ}
    (hr : ![1, r] ∈ W) (ht : ![1, t] ∈ W) : r = t := by
  by_contra h
  apply hW
  have he : ![(0 : ℚ), 1] ∈ W := by
    have hu := W.smul_mem (r - t)⁻¹ (W.sub_mem hr ht)
    convert hu using 1
    funext j
    fin_cases j <;> simp [sub_ne_zero.mpr h]
  apply top_unique
  intro v _
  have hv := W.add_mem (W.smul_mem (v 0) hr) (W.smul_mem (v 1 - v 0 * r) he)
  convert hv using 1
  funext j
  fin_cases j <;> simp

theorem normalize_pair {W : Submodule ℚ (Fin 2 → ℚ)} {q p : ℤ} (hq : q ≠ 0)
    (hw : ![(q : ℚ), (p : ℚ)] ∈ W) : ![1, (p : ℚ) / q] ∈ W := by
  convert W.smul_mem (q : ℚ)⁻¹ hw using 1
  funext j
  fin_cases j <;> simp [hq, div_eq_mul_inv, mul_comm]

/-- A uniform positive gap, including an empty family or spaces without a slope. -/
theorem cover_gap {x : ℝ} (hi : Irrational x)
    (U : Finset (Submodule ℚ (Fin 2 → ℚ))) (hu : ∀ W ∈ U, W ≠ ⊤) :
    ∃ d : ℝ, 0 < d ∧ ∀ W ∈ U, ∀ r : ℚ, ![1, r] ∈ W → d ≤ |x - r| := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert W U _ ih =>
    obtain ⟨d, hd, hgap⟩ := ih fun V h => hu V (Finset.mem_insert_of_mem h)
    have hw := hu W (Finset.mem_insert_self _ _)
    by_cases hs : ∃ r : ℚ, ![1, r] ∈ W
    · obtain ⟨t, ht⟩ := hs
      refine ⟨min d |x - t|, lt_min hd (abs_pos.mpr (sub_ne_zero.mpr (hi.ne_rat t))), ?_⟩
      intro V hv r hr
      rcases Finset.mem_insert.mp hv with rfl | h
      · rw [slope_unique hw hr ht]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hgap V h r hr)
    · refine ⟨d, hd, fun V hv r hr => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact (hs ⟨r, hr⟩).elim
      · exact hgap V h r hr

theorem failure_product_le {x ε : ℝ} {S : Finset ℕ} {q : ℕ} {p : ℤ}
    (hq : 0 < q) (hp : p ≠ 0)
    (he : |x - (p : ℝ) / q| ≤
      (smoothPart S p.natAbs : ℝ) * smoothPart S q * (q : ℝ) ^ (-(2 + ε))) :
    placeProduct (places S) x q p ≤ (q : ℝ) ^ (-ε) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : (0 : ℝ) < smoothPart S p.natAbs := by exact_mod_cast smoothPart_pos _ _
  have ht : (0 : ℝ) < smoothPart S q := by exact_mod_cast smoothPart_pos _ _
  rw [placeProduct_eq S x hq hp, div_le_iff₀ (mul_pos hs ht)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg (q : ℝ))).trans_eq ?_
  rw [Real.rpow_neg hqR.le, Real.rpow_add hqR, Real.rpow_two, Real.rpow_neg hqR.le]
  field_simp

/-- The loss of half the exponent pays for passing from q to the sup height. -/
theorem height_comparison {ε q y : ℝ} (he : 0 < ε) (hq : 1 ≤ q) (hy : |y| ≤ q ^ 2) :
    q ^ (-ε) ≤ (max |q| |y|) ^ (-(ε / 2)) := by
  have hq0 := zero_lt_one.trans_le hq
  rw [abs_of_pos hq0]
  calc
    q ^ (-ε) = (q ^ 2) ^ (-(ε / 2)) := by
      rw [← Real.rpow_natCast_mul hq0.le]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hq0)
      (max_le (le_self_pow₀ hq (by decide)) hy) (by linarith)

theorem ridout_of_cover {x : ℝ} (hi : Irrational x) (hc : TwoPlaceCover x) :
    RidoutBound x := by
  intro S ε hε
  obtain ⟨U, hu, hcov⟩ := hc (places S) (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hgap⟩ := cover_gap hi U hu
  have hx : 0 < 2 * |x| := mul_pos zero_lt_two (abs_pos.mpr hi.ne_zero)
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * |x|)
  obtain ⟨N, hN⟩ := eventually_small_negative_power hε
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hd hx))
  refine ⟨max 2 (max B N), le_max_left _ _, fun p q hq hp => ?_⟩
  have hq0 : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  by_contra! he
  have hrel := he.trans (twosided_rhs_le S ε p q hp hq0)
  obtain ⟨hhalf, hsmall⟩ := lt_min_iff.mp (hN q (by omega))
  have hratio : |(p : ℝ) / q| ≤ 2 * |x| := by
    have ht := abs_sub_abs_le_abs_sub ((p : ℝ) / q) x
    rw [abs_sub_comm] at ht
    have hm := mul_le_mul_of_nonneg_left hhalf.le (abs_nonneg ((p : ℝ) / q))
    linarith only [ht, hm, hrel]
  have hheight : |(p : ℝ)| ≤ (q : ℝ) ^ 2 := by
    have hle := hratio.trans (hB.le.trans (Nat.cast_le.mpr (show B ≤ q by omega)))
    rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR, ← sq] at hle
    exact hle
  have herr : |x - (p : ℝ) / q| < d := by
    apply (hrel.trans (mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hqR.le _))).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hx).mp hsmall
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  obtain ⟨W, hw, hv⟩ := hcov q p (.inl hqZ) (by
    rw [Int.cast_natCast]
    exact (failure_product_le hq0 hp he).trans (height_comparison hε hq1 hheight))
  have hsep := hgap W hw _ (normalize_pair hqZ hv)
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast] at hsep
  exact (not_lt_of_ge hsep) herr

/-- Numerator and denominator supports may differ or overlap. -/
theorem independent_supports {x : ℝ} (h : RidoutBound x) (S T : Finset ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      (smoothPart S p.natAbs : ℝ) * smoothPart T q * (q : ℝ) ^ (-(2 + ε)) <
        |x - (p : ℝ) / q| := by
  obtain ⟨Q, hQ, hl⟩ := h (S ∪ T) ε hε
  refine ⟨Q, hQ, fun p q hq hp => lt_of_le_of_lt ?_ (hl p q hq hp)⟩
  have hp' := smoothPart_mono (Finset.subset_union_left (s₁ := S) (s₂ := T)) p.natAbs
  have hq' := smoothPart_mono (Finset.subset_union_right (s₁ := S) (s₂ := T)) q
  gcongr

theorem reduced_ridout_of_ridout {x : ℝ} (h : RidoutBound x) : ReducedRidoutBound x := by
  intro S ε hε
  obtain ⟨Q, hQ, hb⟩ := h S ε hε
  exact ⟨Q, hQ, fun p q hq hp _ => hb p q hq hp⟩

theorem reduced_ridout_of_cover {x : ℝ} (hi : Irrational x) (hc : TwoPlaceCover x) :
    ReducedRidoutBound x := reduced_ridout_of_ridout (ridout_of_cover hi hc)

theorem s_unit_of_ridout {x : ℝ} (hx : x ≠ 0) (h : RidoutBound x) :
    SUnitRidoutBound x := by
  intro S ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hxabs := abs_pos.mpr hx
  obtain ⟨Q₀, hQ₀, hb⟩ := h S (ε / 2) hε2
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power hε2 (lt_min (by norm_num : (0 : ℝ) < 1)
    (by positivity : 0 < |x| / 2))
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp hps hqs => ?_⟩
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ₀.trans ((le_max_left _ _).trans hq))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hl := hb p q ((le_max_left _ _).trans hq) hp
  rw [smoothPart_eq_self_of_primeFactors_subset (Int.natAbs_pos.mpr hp) hps,
    smoothPart_eq_self_of_primeFactors_subset hq0 hqs] at hl
  let E := (q : ℝ) ^ (-(ε / 2))
  have hE : E < min 1 (|x| / 2) := hsmall q ((le_max_right _ _).trans hq)
  have hE0 : 0 < E := Real.rpow_pos_of_pos hqR _
  have hEE : (q : ℝ) ^ (-ε) = E * E := by
    dsimp only [E]
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  have hre : (p.natAbs : ℝ) * (q : ℝ) * (q : ℝ) ^ (-(2 + ε / 2)) =
      |(p : ℝ) / (q : ℝ)| * E := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_div, abs_of_pos hqR]
    dsimp only [E]
    rw [div_eq_mul_inv (|(p : ℝ)|) (q : ℝ), ← Real.rpow_neg_one, mul_assoc, mul_assoc, ← Real.rpow_add hqR]
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqR]
    congr 2
    ring
  rw [hEE]
  rw [hre] at hl
  by_contra! herr
  have hclose : |x - (p : ℝ) / q| < |x| / 2 :=
    (herr.trans (mul_le_of_le_one_left hE0.le (hE.trans_le (min_le_left _ _)).le)).trans_lt
      (hE.trans_le (min_le_right _ _))
  have ht := abs_sub_abs_le_abs_sub x ((p : ℝ) / q)
  have hratio : |x| / 2 ≤ |(p : ℝ) / q| := by linarith only [ht, hclose]
  exact (not_lt_of_ge herr) ((mul_le_mul_of_nonneg_right
    ((hE.trans_le (min_le_right _ _)).le.trans hratio) hE0.le).trans_lt hl)

theorem denominator_ridout_of_ridout {x : ℝ} (hx : x ≠ 0) (h : RidoutBound x) :
    DenominatorRidoutBound x := by
  intro S ε hε
  obtain ⟨Q, hQ, hbound⟩ := h S ε hε
  obtain ⟨Q', hsmall⟩ := eventually_small_negative_power (by linarith : 0 < 1 + ε) (abs_pos.mpr hx)
  refine ⟨max Q Q', hQ.trans (le_max_left _ _), fun q hq p => ?_⟩
  have hq0 := zero_lt_two.trans_le (hQ.trans ((le_max_left _ _).trans hq))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  by_cases hp : p = 0
  · subst p
    simp only [Int.cast_zero, zero_div, sub_zero]
    calc
      _ ≤ (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by gcongr; exact_mod_cast smoothPart_le S hq0
      _ = (q : ℝ) ^ (-(1 + ε)) := by
        nth_rw 1 [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hqR]
        congr 1
        ring
      _ < _ := hsmall q ((le_max_right _ _).trans hq)
  · have hpos : (1 : ℝ) ≤ smoothPart S p.natAbs := by
      exact_mod_cast smoothPart_pos S p.natAbs
    have hs : (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) ≤
        (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by
      calc
        _ = 1 * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by ring
        _ ≤ _ := by gcongr
    exact hs.trans_lt (hbound p q ((le_max_left _ _).trans hq) hp)

theorem fixed_base_of_denominator {x : ℝ} (h : DenominatorRidoutBound x)
    (b : ℕ) (hb : 2 ≤ b) : FixedBaseLowerBound x b := by
  intro δ ν _ _ hν
  let ε := ν - (1 + δ)
  have hε : 0 < ε := sub_pos.mpr hν
  obtain ⟨Q, hQ, hlower⟩ := h b.primeFactors ε hε
  refine ⟨Q, fun c n hc hq hpart p => ?_⟩
  let q := c * b ^ n
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ.trans hq)
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hb0 : b ≠ 0 := by omega
  have hbn := smoothPart_pow (Nat.pos_of_ne_zero hb0) (Finset.Subset.refl b.primeFactors) n
  have hs : (q : ℝ) ≤ (c : ℝ) * (smoothPart b.primeFactors q : ℝ) := by
    dsimp only [q]
    rw [smoothPart_mul _ (by omega : c ≠ 0) (pow_ne_zero _ hb0), hbn]
    push_cast
    have hs0 : (1 : ℝ) ≤ smoothPart b.primeFactors c := by
      exact_mod_cast smoothPart_pos b.primeFactors c
    calc
      _ = (c : ℝ) * (1 * (b : ℝ) ^ n) := by ring
      _ ≤ _ := by gcongr
  have hpow : (q : ℝ) ^ (1 - δ) ≤ smoothPart b.primeFactors q := by
    rw [Real.rpow_sub hqR, Real.rpow_one]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hqR _)).mpr
      (hs.trans (by
        rw [mul_comm (smoothPart b.primeFactors q : ℝ)]
        exact mul_le_mul_of_nonneg_right hpart (Nat.cast_nonneg _)))
  exact (calc
    (q : ℝ) ^ (-ν) = (q : ℝ) ^ (1 - δ) * (q : ℝ) ^ (-(2 + ε)) := by
      rw [← Real.rpow_add hqR]
      congr 1
      dsimp only [ε]
      ring
    _ ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by gcongr).trans_lt
      (hlower q hq p)

/-- The floor realizes exponent one at every positive scale. -/
theorem floor_approx_one (x : ℝ) {q : ℝ} (hq : 0 < q) :
    |x - (⌊q * x⌋ : ℝ) / q| < q ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one, ← one_div, lt_div_iff₀ hq]
  have he : (x - (⌊q * x⌋ : ℝ) / q) * q =
      q * x - (⌊q * x⌋ : ℝ) := by field_simp
  calc
    _ = |(x - (⌊q * x⌋ : ℝ) / q) * q| := by
      rw [abs_mul, abs_of_pos hq]
    _ < _ := by
      rw [he, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (q * x)]

/-- The irrationality exponent computed on the written denominators b^n. -/
def fixedBaseExponent (x : ℝ) (b : ℕ) : ℝ :=
  sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| < ((b : ℝ) ^ n) ^ (-ν)}

theorem fixed_base_exponent_eq_one {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (h : FixedBaseLowerBound x b) : fixedBaseExponent x b = 1 := by
  let A : Set ℝ := {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| < ((b : ℝ) ^ n) ^ (-ν)}
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hb)
  have hs : (1 : ℝ) ∈ A := by
    refine ⟨zero_lt_one, fun N => ⟨N, le_rfl, ⌊(b : ℝ) ^ N * x⌋, ?_⟩⟩
    exact floor_approx_one x (pow_pos hbR N)
  have hUpper : (1 : ℝ) ∈ upperBounds A := by
    intro ν hν
    by_contra! hlt
    obtain ⟨Q, hQ⟩ := h 0 ν le_rfl (by norm_num) (by simpa using hlt)
    obtain ⟨n, hn, p, hp⟩ := hν.2 Q
    have hqn : Q ≤ 1 * b ^ n := by
      simpa only [one_mul] using hn.trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb n))
    have hl := hQ 1 n le_rfl hqn (by simp) p
    norm_num at hl
    exact (not_lt_of_ge hl.le) hp
  exact le_antisymm (csSup_le ⟨1, hs⟩ hUpper) (le_csSup ⟨1, hUpper⟩ hs)

theorem fixed_base_exponent_of_ridout {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) : fixedBaseExponent x b = 1 :=
  fixed_base_exponent_eq_one hb
    (fixed_base_of_denominator (denominator_ridout_of_ridout hx hr) b hb)

end Ridout2
