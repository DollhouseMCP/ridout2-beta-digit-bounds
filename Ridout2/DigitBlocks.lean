-- Digit conventions and floor arguments adapted from ArctanPartlySmooth
-- (Apache-2.0, see NOTICE). Both smooth factors are kept through cancellation.
import Ridout2.CoverToRidout
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.LinearCombination

/-! # Repetitions with two smooth factors

Digit zero is the first digit after the radix point. Equal blocks may overlap.
The cutoff depends on i+s, so the shift can grow without any restriction.
-/

noncomputable section
namespace Ridout2
open Filter
open scoped Topology

def baseDigit (b : ℕ) (x : ℝ) (i : ℕ) : ℤ :=
  ⌊(b : ℝ) ^ (i + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ i * x⌋

def prefixDiff (b : ℕ) (x : ℝ) (i s : ℕ) : ℤ :=
  ⌊(b : ℝ) ^ (i + s) * x⌋ - ⌊(b : ℝ) ^ i * x⌋

def EqualBlocks (b : ℕ) (x : ℝ) (i s L : ℕ) : Prop :=
  ∀ j < L, baseDigit b x (i + s + j) = baseDigit b x (i + j)

theorem prefixDiff_shift {b i s L : ℕ} {x : ℝ} (h : EqualBlocks b x i s L) :
    ⌊(b : ℝ) ^ (i + s + L) * x⌋ - ⌊(b : ℝ) ^ (i + L) * x⌋ =
      (b : ℤ) ^ L * prefixDiff b x i s := by
  induction L with
  | zero => simp [prefixDiff]
  | succ L ih =>
    have he := h L L.lt_succ_self
    unfold baseDigit at he
    rw [pow_succ', mul_assoc, ← ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      ← Nat.add_assoc, ← Nat.add_assoc i L]
    linear_combination he

/-- The integer is the actual prefix difference, even at a negative target. -/
theorem equal_blocks_error {b i s L : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : EqualBlocks b x i s L) :
    (b : ℝ) ^ L * |((b ^ i * (b ^ s - 1) : ℕ) : ℝ) * x - prefixDiff b x i s| < 1 := by
  have hfloor : (⌊(b : ℝ) ^ (i + s + L) * x⌋ : ℝ) - (⌊(b : ℝ) ^ (i + L) * x⌋ : ℝ) =
      (b : ℝ) ^ L * (prefixDiff b x i s : ℝ) := by exact_mod_cast prefixDiff_shift h
  have hbs : 1 ≤ b ^ s := Nat.one_le_pow s b (by omega)
  rw [← abs_of_nonneg (pow_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) L),
    ← abs_mul, mul_sub, ← hfloor, Nat.cast_mul, Nat.cast_sub hbs, Nat.cast_one, Nat.cast_pow,
    Nat.cast_pow]
  have he : (b : ℝ) ^ L * (b ^ i * ((b : ℝ) ^ s - 1) * x) =
      (b : ℝ) ^ (i + s + L) * x - (b : ℝ) ^ (i + L) * x := by
    simp only [pow_add]
    ring
  rw [he, abs_lt]
  constructor <;> linarith only [Int.floor_le ((b : ℝ) ^ (i + s + L) * x),
    Int.lt_floor_add_one ((b : ℝ) ^ (i + s + L) * x), Int.floor_le ((b : ℝ) ^ (i + L) * x),
    Int.lt_floor_add_one ((b : ℝ) ^ (i + L) * x)]

/-- Transfer a strict scaled error to a bound on the two smooth parts.
The same estimate with p allowed to vanish will be used for digit runs. -/
theorem scaled_content_lt {x ε q a t : ℝ} {p : ℤ}
    (hq : 0 < q) (ht : 0 < t)
    (hl : a * q ^ (-(2 + ε)) < |x - (p : ℝ) / q|)
    (hu : t * |q * x - p| ≤ 1) : t * a < q * q ^ ε := by
  have hr := Real.rpow_pos_of_pos hq ε
  have he : q * x - p = q * (x - (p : ℝ) / q) := by field_simp
  rw [he, abs_mul, abs_of_pos hq] at hu
  rw [Real.rpow_neg hq.le, Real.rpow_add hq, Real.rpow_two, ← div_eq_mul_inv] at hl
  have hm := (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl hq) ht).trans_le hu
  field_simp at hm
  exact hm

theorem block_denominator_bounds {b s : ℕ} (hb : 2 ≤ b) (hs : 1 ≤ s) (i : ℕ) :
    i + s ≤ 2 * (b ^ i * (b ^ s - 1)) ∧ b ^ i * (b ^ s - 1) ≤ b ^ (i + s) := by
  have hbs : 2 ≤ b ^ s := hb.trans (Nat.le_self_pow (by omega) b)
  constructor
  · calc
      _ ≤ b ^ (i + s) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
      _ ≤ _ := by
        rw [pow_add, mul_left_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem prefixDiff_ne_zero {b i s L : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : EqualBlocks b x i s L) (hlarge : 1 < ((b ^ i * (b ^ s - 1) : ℕ) : ℝ) * |x|) :
    prefixDiff b x i s ≠ 0 := by
  intro hp
  have he := equal_blocks_error hb h
  rw [hp, Int.cast_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at he
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) hlarge.le)) he

/-- Cancellation of the common base power leaves both remaining prime products. -/
theorem cancel_block_power {b i s L : ℕ} {ε : ℝ} {p : ℤ} {S : Finset ℕ}
    (hb : 2 ≤ b) (hs : 1 ≤ s) (hS : b.primeFactors ⊆ S) (hε : 0 < ε)
    (h : (b : ℝ) ^ L *
        ((smoothPart S p.natAbs : ℝ) * smoothPart S (b ^ i * (b ^ s - 1))) <
      ((b ^ i * (b ^ s - 1) : ℕ) : ℝ) * ((b ^ i * (b ^ s - 1) : ℕ) : ℝ) ^ ε) :
    (b : ℝ) ^ L * smoothPart S p.natAbs * smoothPart S (b ^ s - 1) <
      (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) := by
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hbs : 2 ≤ b ^ s := hb.trans (Nat.le_self_pow (by omega) b)
  rw [smoothPart_mul S (pow_ne_zero _ hb0.ne') (by omega : b ^ s - 1 ≠ 0),
    smoothPart_pow hb0 hS, Nat.cast_mul (b ^ i) (smoothPart S _), Nat.cast_pow] at h
  have hq : ((b ^ i * (b ^ s - 1) : ℕ) : ℝ) ≤ (b : ℝ) ^ (i + s) := by
    exact_mod_cast (block_denominator_bounds hb hs i).2
  apply lt_of_mul_lt_mul_left _ (pow_pos hbR i).le
  calc
    _ = (b : ℝ) ^ L * ((smoothPart S p.natAbs : ℝ) *
        ((b : ℝ) ^ i * smoothPart S (b ^ s - 1))) := by ring
    _ < _ := h
    _ ≤ (b : ℝ) ^ (i + s) * ((b : ℝ) ^ (i + s)) ^ ε := by gcongr
    _ = _ := by
      rw [Real.rpow_add hbR, Real.rpow_natCast, mul_comm ε, ← Nat.cast_add,
        Real.rpow_natCast_mul hbR.le, pow_add]
      ring

/-- Uniform in both positions. L may be zero. No logarithms enter this estimate. -/
theorem two_sided_blocks_pow {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b x i s L →
      (b : ℝ) ^ L * smoothPart S (prefixDiff b x i s).natAbs * smoothPart S (b ^ s - 1) <
        (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) := by
  obtain ⟨Q, hQ, hlow⟩ := hr S ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / |x|)
  refine ⟨2 * max Q M, fun i s L hs hn he => ?_⟩
  let q := b ^ i * (b ^ s - 1)
  have hq2 : i + s ≤ 2 * q := (block_denominator_bounds hb hs i).1
  have hq : Q ≤ q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlarge : 1 < (q : ℝ) * |x| :=
    (div_lt_iff₀ (abs_pos.mpr hx)).mp (hM.trans_le (Nat.cast_le.mpr (by omega)))
  have hp := prefixDiff_ne_zero hb he hlarge
  exact cancel_block_power hb hs hS hε (scaled_content_lt hqR (pow_pos hbR L)
    (hlow _ q hq hp) (equal_blocks_error hb he).le)

/-- Exact equivalence, with all three positive arguments checked. -/
theorem block_pow_iff_logb {b : ℕ} (hb : 2 ≤ b) (L : ℕ) {a c : ℕ}
    (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    (b : ℝ) ^ L * a * c < (b : ℝ) ^ y ↔
      (L : ℝ) + Real.logb b a + Real.logb b c < y := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 := zero_lt_one.trans hb1
  rw [← Real.logb_lt_iff_lt_rpow hb1 (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one hb1, mul_one]

/-- Repeated digits pay for both the numerator and the non-base denominator factor. -/
theorem two_sided_blocks_logb {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b x i s L →
      (L : ℝ) + Real.logb b (smoothPart S (prefixDiff b x i s).natAbs) +
        Real.logb b (smoothPart S (b ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) := by
  obtain ⟨N, hn⟩ := two_sided_blocks_pow hx hr hb hS hε
  exact ⟨N, fun i s L hs hi he =>
    (block_pow_iff_logb hb L (smoothPart_pos _ _) (smoothPart_pos _ _) _).mp (hn i s L hs hi he)⟩

theorem equal_blocks_length {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b x i s L →
      (L : ℝ) < (s : ℝ) + ε * ((i : ℝ) + s) := by
  obtain ⟨N, hn⟩ := two_sided_blocks_logb hx hr hb (Finset.Subset.refl b.primeFactors) hε
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hnn (n : ℕ) : 0 ≤ Real.logb b (smoothPart b.primeFactors n) :=
    Real.logb_nonneg hb1 (by exact_mod_cast smoothPart_pos b.primeFactors n)
  refine ⟨N, fun i s L hs hi he => ?_⟩
  exact (le_add_of_nonneg_right (hnn _)).trans_lt
    ((le_add_of_nonneg_right (hnn _)).trans_lt (hn i s L hs hi he))

def UniformPeriodicBlockBound (x : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n k M : ℕ, 1 ≤ k → N ≤ n + k →
      (∀ j : ℕ, j + k < M → baseDigit b x (n + j + k) = baseDigit b x (n + j)) →
      (M : ℝ) < 2 * (k : ℝ) + ε * ((n + k : ℕ) : ℝ)

/-- M counts the whole periodic segment, including the initial period. -/
theorem uniform_periodic_of_ridout {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x) :
    UniformPeriodicBlockBound x := by
  intro b hb ε hε
  obtain ⟨N, hn⟩ := equal_blocks_length hx hr hb hε
  refine ⟨N, fun n k M hk hnk he => ?_⟩
  have hper : EqualBlocks b x n k (M - k) := by
    intro j hj
    rw [show n + k + j = n + j + k by omega]
    exact he j (by omega)
  have hl := hn n k (M - k) hk hnk hper
  have hm : (M : ℝ) ≤ ((M - k : ℕ) : ℝ) + k := by
    exact_mod_cast (show M ≤ M - k + k by omega)
  rw [Nat.cast_add]
  linarith only [hm, hl]

def mixedRadixProd (b : ℕ → ℕ) (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, b j

def mixedRadixDigit (b : ℕ → ℕ) (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(mixedRadixProd b (n + 1) : ℝ) * x⌋ - (b n : ℤ) * ⌊(mixedRadixProd b n : ℝ) * x⌋

def ExtremeRun (b : ℕ → ℕ) (x : ℝ) (n L : ℕ) : Prop :=
  (∀ j < L, mixedRadixDigit b x (n + j) = 0) ∨
  (∀ j < L, mixedRadixDigit b x (n + j) = (b (n + j) : ℤ) - 1)

theorem mixedRadixProd_succ (b : ℕ → ℕ) (n : ℕ) :
    mixedRadixProd b (n + 1) = mixedRadixProd b n * b n :=
  Finset.prod_range_succ b n

theorem mixedRadixProd_large {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) (n : ℕ) :
    n < mixedRadixProd b n := by
  apply Nat.lt_two_pow_self.trans_le
  induction n with
  | zero => simp [mixedRadixProd]
  | succ n ih =>
    rw [mixedRadixProd_succ, pow_succ]
    exact Nat.mul_le_mul ih (hb n)

/-- Adding one to the prefix in the maximal case makes the same recursion
work at either endpoint of a digit interval. -/
theorem mixed_run_identity {b : ℕ → ℕ} {x : ℝ} {n L : ℕ} {e : ℤ}
    (hr : ∀ j < L, mixedRadixDigit b x (n + j) = ((b (n + j) : ℤ) - 1) * e) :
    (mixedRadixProd b n : ℤ) * (⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ + e) =
      (mixedRadixProd b (n + L) : ℤ) * (⌊(mixedRadixProd b n : ℝ) * x⌋ + e) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have he := hr L L.lt_succ_self
    unfold mixedRadixDigit at he
    have hprev := ih fun j hj => hr j (Nat.lt_succ_of_lt hj)
    have hstep : ⌊(mixedRadixProd b (n + L + 1) : ℝ) * x⌋ + e =
        (b (n + L) : ℤ) * (⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ + e) := by
      linear_combination he
    rw [← Nat.add_assoc, hstep, mixedRadixProd_succ, Nat.cast_mul, mul_left_comm,
      hprev]
    ring

theorem mixed_run_error {b : ℕ → ℕ} {x : ℝ} {n L : ℕ}
    (hb : ∀ i, 2 ≤ b i) (hr : ExtremeRun b x n L) :
    ∃ p : ℤ, ((mixedRadixProd b (n + L) : ℝ) / mixedRadixProd b n) *
      |(mixedRadixProd b n : ℝ) * x - p| ≤ 1 := by
  obtain ⟨e, he, hrec⟩ : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ∀ j < L, mixedRadixDigit b x (n + j) = ((b (n + j) : ℤ) - 1) * e := by
    rcases hr with h | h
    · exact ⟨0, .inl rfl, by simpa using h⟩
    · exact ⟨1, .inr rfl, by simpa using h⟩
  set q := mixedRadixProd b n
  set r := mixedRadixProd b (n + L)
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le n).trans_lt (mixedRadixProd_large hb n)
  have hr' : (0 : ℝ) < r := by
    exact_mod_cast (Nat.zero_le (n + L)).trans_lt (mixedRadixProd_large hb (n + L))
  let p := ⌊(q : ℝ) * x⌋ + e
  refine ⟨p, ?_⟩
  have hid : (q : ℝ) * ((⌊(r : ℝ) * x⌋ : ℝ) + e) = (r : ℝ) * p := by
    exact_mod_cast mixed_run_identity hrec
  have hmul : ((r : ℝ) / q) * (q * x - (p : ℝ)) =
      r * x - ((⌊(r : ℝ) * x⌋ : ℝ) + e) := by
    field_simp
    linear_combination hid
  rw [← abs_of_pos (div_pos hr' hq), ← abs_mul, hmul, abs_le]
  rcases he with rfl | rfl <;> push_cast <;> constructor <;>
    linarith only [Int.floor_le ((r : ℝ) * x), Int.lt_floor_add_one ((r : ℝ) * x)]

/-- A finite-denominator estimate with the cofactor visible. No limit is needed. -/
theorem mixed_run_cofactor {x : ℝ} (hd : DenominatorRidoutBound x)
    {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) (S : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, ExtremeRun b x n L →
      Real.log ((mixedRadixProd b (n + L) : ℝ) / mixedRadixProd b n) <
        Real.log (cofactor S (mixedRadixProd b n)) + ε * Real.log (mixedRadixProd b n) := by
  obtain ⟨Q, hQ, hl⟩ := hd S ε hε
  filter_upwards [eventually_ge_atTop Q] with n hn
  intro L he
  obtain ⟨p, hp⟩ := mixed_run_error hb he
  let q := mixedRadixProd b n
  let r := mixedRadixProd b (n + L)
  have hq : Q ≤ q := hn.trans (mixedRadixProd_large hb n).le
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hrR : (0 : ℝ) < r := by
    exact_mod_cast (Nat.zero_le _).trans_lt (mixedRadixProd_large hb (n + L))
  have hs : (0 : ℝ) < smoothPart S q := by exact_mod_cast smoothPart_pos _ _
  have hc : (0 : ℝ) < cofactor S q := by exact_mod_cast cofactor_pos S hq0
  have hprod : (cofactor S q : ℝ) * smoothPart S q = q := by
    exact_mod_cast cofactor_mul_smoothPart S q
  have hlt : (r : ℝ) / q < (cofactor S q : ℝ) * (q : ℝ) ^ ε := by
    apply lt_of_mul_lt_mul_right _ hs.le
    refine (scaled_content_lt hqR (div_pos hrR hqR) (hl q hq p) hp).trans_eq ?_
    rw [mul_right_comm, hprod]
  have hlog := Real.log_lt_log (div_pos hrR hqR) hlt
  rwa [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hqR _).ne', Real.log_rpow hqR] at hlog

def SmallCofactor (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  Tendsto (fun n => Real.log (cofactor S (mixedRadixProd b n)) /
    Real.log (mixedRadixProd b n)) atTop (𝓝 0)

theorem mixed_radix_runs_of_denominator {x : ℝ} (hd : DenominatorRidoutBound x)
    {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) {S : Finset ℕ} (hc : SmallCofactor b S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, ExtremeRun b x n L →
      Real.log ((mixedRadixProd b (n + L) : ℝ) / mixedRadixProd b n) <
        ε * Real.log (mixedRadixProd b n) := by
  unfold SmallCofactor at hc
  filter_upwards [mixed_run_cofactor hd hb S (half_pos hε),
    hc.eventually (Iio_mem_nhds (half_pos hε)), eventually_ge_atTop 1] with n hl hn hn1
  have hlog := Real.log_pos (by exact_mod_cast hn1.trans_lt (mixedRadixProd_large hb n) :
    (1 : ℝ) < mixedRadixProd b n)
  have hsmall := (div_lt_iff₀ hlog).mp hn
  intro L he
  linarith only [hl L he, hsmall]

theorem mixed_radix_runs {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) {S : Finset ℕ} (hc : SmallCofactor b S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, ExtremeRun b x n L →
      Real.log ((mixedRadixProd b (n + L) : ℝ) / mixedRadixProd b n) <
        ε * Real.log (mixedRadixProd b n) :=
  mixed_radix_runs_of_denominator (denominator_ridout_of_ridout hx hr) hb hc hε

@[simp] theorem mixedRadixProd_const (b n : ℕ) :
    mixedRadixProd (fun _ => b) n = b ^ n := by simp [mixedRadixProd]

theorem extreme_runs {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ,
      ((∀ j < L, baseDigit b x (n + j) = 0) ∨
       (∀ j < L, baseDigit b x (n + j) = (b : ℤ) - 1)) → (L : ℝ) < ε * n := by
  have hb0 : 0 < b := by omega
  have hc : SmallCofactor (fun _ => b) b.primeFactors := by
    have hco (n : ℕ) : cofactor b.primeFactors (b ^ n) = 1 := by
      rw [cofactor, smoothPart_pow hb0 (Finset.Subset.refl _), Nat.div_self (pow_pos hb0 n)]
    simp [SmallCofactor, hco]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < b by omega) : (1 : ℝ) < b)
  filter_upwards [mixed_radix_runs hx hr (fun _ => hb) hc hε] with n hn
  intro L he
  have hl := hn L (by simpa [ExtremeRun, mixedRadixDigit, baseDigit] using he)
  simp only [mixedRadixProd_const, Nat.cast_pow, Real.log_div (pow_pos hbR _).ne'
    (pow_pos hbR _).ne', Real.log_pow, Nat.cast_add] at hl
  apply lt_of_mul_lt_mul_right _ hlog.le
  linarith only [hl]

theorem zero_runs {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, (∀ j < L, baseDigit b x (n + j) = 0) →
      (L : ℝ) < ε * n := by
  filter_upwards [extreme_runs hx hr hb hε] with n hn using fun L he => hn L (.inl he)

theorem maximal_runs {x : ℝ} (hx : x ≠ 0) (hr : RidoutBound x)
    {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, (∀ j < L, baseDigit b x (n + j) = (b : ℤ) - 1) →
      (L : ℝ) < ε * n := by
  filter_upwards [extreme_runs hx hr hb hε] with n hn using fun L he => hn L (.inr he)

end Ridout2
