import LemniscateDyadic.Parameters
import LemniscateDyadic.SiegelLandauThresholds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LemniscateDyadic.SiegelLandau

open QuadraticPi OAI OAI.PiExponent SeparatedWeightPA PAWeightGeometry
open LemniscateDataConstruction LemniscateSquareParameters

def step (ε : ℚ) : ℚ := min ε 1 / 128

def dimensionHalf (ε : ℚ) : ℕ := ⌈100000 / (step ε)^8⌉₊ + 1

/-- The dimension is even so the square-grid side only uses rational powers and a floor. -/
def tupleLength (ε : ℚ) : ℕ := 2 * dimensionHalf ε

def minWeight (ε : ℚ) : ℕ :=
  ⌈(8 * (tupleLength ε : ℚ) + 16) / (step ε)^2⌉₊ + 1

def theta (t : ℚ) : ℚ := 1 - 2*t + 8*t^2
def cutoffA (t : ℚ) : ℚ := 1 - t
def cutoffB (t : ℚ) : ℚ := 1 - t + t^2
def gridRate (t : ℚ) : ℚ := 1 + t - 2*t^2

def gridSide (ε : ℚ) : ℕ := ⌊gridRate (step ε) ^ dimensionHalf ε⌋₊

def degreeWeight (ε : ℚ) : ℚ := (cutoffB (step ε) ^ tupleLength ε)⁻¹

def jetWeight (ε : ℚ) : ℚ :=
  4 * (gridSide ε : ℚ)^2 * theta (step ε)^tupleLength ε * degreeWeight ε

def sigma (ε : ℚ) : ℚ :=
  (step ε)^2 / (16 * ((tupleLength ε : ℚ) + 1))

theorem step_pos {ε : ℚ} (hε : 0 < ε) : 0 < step ε := by
  unfold step
  positivity

theorem step_le (ε : ℚ) : step ε ≤ 1 / 128 :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

private theorem step_cast_pos {ε : ℚ} (he : 0 < ε) : 0 < (step ε : ℝ) :=
  Rat.cast_pos.mpr (step_pos he)

private theorem step_cast_le (ε : ℚ) : (step ε : ℝ) ≤ 1 / 128 := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr (step_le ε)

private theorem parameter_margins {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1 / 128) :
    let θ := 1 - 2*t + 8*t^2
    let A := 1 - t
    let B := 1 - t + t^2
    let C := 1 + t - 2*t^2
    0 < θ ∧ θ < A ∧ 0 < A ∧ A < B ∧ B < 1 ∧ 1 + t^2 ≤ C ∧ C ≤ 2 ∧
    (1 + t^2) * A ≤ B ∧ (1 + t^2) * B ≤ C * θ ∧
    (1 + t^2) * (C * B) ≤ 1 ∧ (1 + t^2) * (C * θ) ≤ 1 ∧
    4 * t^2 < (2 + 128*t) * (A * (1 - t^2) - θ) - (1 - θ) := by
  dsimp
  have h2 : t^2 ≤ t / 128 := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have h3 : t^3 ≤ t^2 / 128 := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
  have h4 : t^4 ≤ t^3 / 128 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 3) (sub_nonneg.mpr ht₁)]
  have h5 : t^5 ≤ t^4 / 128 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 4) (sub_nonneg.mpr ht₁)]
  have h6 : t^6 ≤ t^5 / 128 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 5) (sub_nonneg.mpr ht₁)]
  have hp : 0 < t^2 := pow_pos ht _
  have hp3 : 0 ≤ t^3 := by positivity
  have hp4 : 0 ≤ t^4 := by positivity
  have hp5 : 0 ≤ t^5 := by positivity
  have hp6 : 0 ≤ t^6 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

noncomputable abbrev parameters {ε : ℚ} (hε : 0 < ε) :
    Parameters (2 + ((min ε 1 : ℚ) : ℝ)) := by
  let t : ℝ := step ε
  have ht : 0 < t := step_cast_pos hε
  have ht₁ : t ≤ 1/128 := step_cast_le ε
  have h := parameter_margins ht ht₁
  have hθ := h.1
  have hθA := h.2.1
  have hA := h.2.2.1
  have hAB := h.2.2.2.1
  have hB := h.2.2.2.2.1
  have hC := h.2.2.2.2.2.1
  have hBC := h.2.2.2.2.2.2.2.2.1
  have hCB := h.2.2.2.2.2.2.2.2.2.1
  have hCθ := h.2.2.2.2.2.2.2.2.2.2.1
  have hgap := h.2.2.2.2.2.2.2.2.2.2.2
  have hεt : ((min ε 1 : ℚ) : ℝ) = 128 * t := by
    simp only [t, step, Rat.cast_div, Rat.cast_ofNat]
    ring
  have hc : 1 < 1 + t - 2*t^2 := (lt_add_of_pos_right _ (sq_pos_of_pos ht)).trans_le hC
  have hb : 0 < 1 - t + t^2 := hA.trans hAB
  have ht2 : 0 < t^2 := by positivity
  have hpos : 0 < 2 + ((min ε 1 : ℚ) : ℝ) := by rw [hεt]; positivity
  have hm : 0 ≤ (1 - t) * t^2 := by positivity
  refine ⟨theta (step ε), cutoffA (step ε), cutoffB (step ε), gridRate (step ε), t^2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht2, by nlinarith, ?_⟩
  all_goals simp only [theta, cutoffA, cutoffB, gridRate, Rat.cast_sub, Rat.cast_add,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, ← show (step ε : ℝ) = t from rfl]
  · exact hθ
  · exact hθA
  · exact hAB
  · exact hB
  · rw [hεt]
    nlinarith [mul_nonneg hpos.le hm]
  · exact hc
  · exact (lt_div_iff₀ (by linarith : 0 < 1 + t - 2*t^2)).2 (by
      nlinarith [mul_pos ht2 (mul_pos (by linarith : 0 < 1 + t - 2*t^2) hb)])
  · nlinarith [mul_pos ht2 hb]
  · nlinarith [mul_pos ht2 (mul_pos (by linarith : 0 < 1 + t - 2*t^2) hθ)]
  · rw [hεt]
    linarith


private theorem gridSide_eq {ε : ℚ} (he : 0 < ε) :
    gridSide ε = squareSide (gridRate (step ε) : ℝ) (tupleLength ε) := by
  have hC : 0 ≤ (gridRate (step ε) : ℝ) := (parameters he).C_pos.le
  rw [gridSide, squareSide, tupleLength, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg hC _)]
  let x := gridRate (step ε) ^ dimensionHalf ε
  change ⌊x⌋₊ = ⌊(↑(gridRate (step ε)) : ℝ)^dimensionHalf ε⌋₊
  rw [← Rat.cast_pow]
  have hxp : 0 ≤ x := pow_nonneg (Rat.cast_nonneg.mp hC) _
  symm
  apply (Nat.floor_eq_iff (by exact Rat.cast_nonneg.mpr hxp)).2
  have ha := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le hxp)
  have hb := (Rat.cast_lt (K := ℝ)).mpr (Nat.lt_floor_add_one x)
  push_cast at ha hb
  exact ⟨ha,hb⟩

private theorem bernoulli_lower (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    1 + (k : ℝ) * s ≤ (1 + s)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg s)])
      (mul_le_mul_of_nonneg_right ih (by positivity))

private theorem dimension_margins {ε : ℚ} (he : 0 < ε) :
    let s := (step ε : ℝ)^2
    let m := tupleLength ε
    10000 * ((m : ℝ) + 1) / s^2 < (1 + s)^m := by
  dsimp
  let t : ℝ := step ε
  let k := dimensionHalf ε
  have ht : 0 < t := step_cast_pos he
  have ht₁ : t ≤ 1 / 128 := step_cast_le ε
  have ht2 : 0 < t^2 := by positivity
  have hkbig : 100000 / t^8 < (k : ℝ) := by
    have h := Nat.le_ceil (100000 / (step ε)^8 : ℚ)
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at hh
    dsimp [k, dimensionHalf]
    push_cast
    linarith
  have hkone : 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ k)
  have hk' : 30000 < (k : ℝ) * t^8 := by
    have := (div_lt_iff₀ (pow_pos ht 8)).mp hkbig
    linarith
  change 10000 * ((tupleLength ε : ℝ) + 1) / (t^2)^2 < (1 + t^2)^tupleLength ε
  change 10000 * (((2*k : ℕ) : ℝ) + 1) / (t^2)^2 < (1+t^2)^(2*k)
  rw [mul_comm 2 k, pow_mul]
  push_cast
  have hB := bernoulli_lower (t^2) ht2.le k
  refine (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hB 2))
  apply (div_lt_iff₀ (by positivity)).2
  have hprod := mul_lt_mul_of_pos_left hk' (show 0 < (k : ℝ) by linarith)
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (pow_nonneg ht.le 6), pow_nonneg ht.le 4]


theorem tupleLength_pos (ε : ℚ) : 0 < tupleLength ε := by
  unfold tupleLength dimensionHalf
  omega

private theorem gridSide_pos {ε : ℚ} (he : 0 < ε) : 0 < gridSide ε := by
  rw [gridSide_eq he]
  exact squareSide_one_le _ (parameters he).one_lt_C.le _

abbrev baseData {ε : ℚ} (he : 0 < ε) : BaseData := by
  have ht : 0 < theta (step ε) := by exact_mod_cast (parameters he).theta_pos
  have hB : 0 < cutoffB (step ε) := by exact_mod_cast (parameters he).B_pos
  have hn := gridSide_pos he
  have hw : 0 < degreeWeight ε := inv_pos.mpr (pow_pos hB _)
  have hv : 0 < jetWeight ε := by
    have hnr : 0 < (gridSide ε : ℚ) := by exact_mod_cast hn
    unfold jetWeight
    positivity
  have hvol : (gridSide ε : ℚ)^2 * (degreeWeight ε / jetWeight ε) *
      theta (step ε)^tupleLength ε = 1/4 := by
    unfold jetWeight
    field_simp [ne_of_gt hw, ne_of_gt ht, show (gridSide ε : ℚ) ≠ 0 by exact_mod_cast hn.ne']
  refine {
    m := tupleLength ε, K := gridSide ε ^ 2
    w0 := degreeWeight ε, v0 := jetWeight ε, theta := theta (step ε)
    m_pos := tupleLength_pos ε, K_pos := pow_pos hn _
    w0_pos := hw, v0_pos := hv, theta_pos := ht
    theta_lt_one := by exact_mod_cast (parameters he).theta_lt_one
    fiber_volume := ?_, total_volume := ?_ }
  · exact_mod_cast (show (gridSide ε : ℝ)^2 * (theta (step ε) : ℝ)^tupleLength ε < 1 by
      rw [gridSide_eq he]
      simpa only [squareDimensionK, Nat.cast_pow] using squareDimension_volume_lt_one (parameters he).theta (parameters he).C
        (parameters he).theta_pos (parameters he).C_pos.le (parameters he).C_theta_lt_one
        (tupleLength ε) (tupleLength_pos ε))
  · push_cast
    rw [hvol]
    norm_num

private theorem volume_eq {ε : ℚ} (he : 0 < ε) :
    let B := baseData he
    (B.K : ℚ) * (B.w0 / B.v0) * B.theta^B.m = 1/4 := by
  dsimp [baseData, jetWeight]
  push_cast
  have ht : theta (step ε) ≠ 0 := (baseData he).theta_pos.ne'
  have hw : degreeWeight ε ≠ 0 := (baseData he).w0_pos.ne'
  field_simp [ht, hw, show (gridSide ε : ℚ) ≠ 0 by exact_mod_cast (gridSide_pos he).ne']

theorem gridWeight_cast {ε : ℚ} (he : 0 < ε) :
    let P := parameters he
    ((jetWeight ε : ℚ) : ℝ) = squareDimensionV P.theta P.B P.C (tupleLength ε) ∧
      ((degreeWeight ε : ℚ) : ℝ) = squareDimensionW P.B (tupleLength ε) ∧
      (((gridSide ε)^2 : ℕ) : ℝ) = squareDimensionK P.C (tupleLength ε) := by
  have hW : (degreeWeight ε : ℝ) = squareDimensionW ((parameters he).B : ℝ) (tupleLength ε) := by
    change (degreeWeight ε : ℝ) = squareDimensionW (cutoffB (step ε) : ℝ) _
    simp [degreeWeight, squareDimensionW]
  refine ⟨?_, hW, ?_⟩
  · simp only [jetWeight, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast,
      gridSide_eq he, squareDimensionV, squareDimensionK, Nat.cast_pow, squareDimensionW, degreeWeight, Rat.cast_inv]
  · change (((gridSide ε)^2 : ℕ) : ℝ) = (squareDimensionK (gridRate (step ε)) _ : ℝ)
    simp only [gridSide_eq he, squareDimensionK]

theorem separation_pos {ε : ℚ} (he : 0 < ε) :
    0 < separation (baseData he) (sigma ε) := by
  have hσ : 0 < sigma ε := by unfold sigma; positivity [step_pos he]
  have hc := LemniscateComparisonConstant.constant_pos (baseData he) _ hσ
  unfold separation
  exact mul_pos hc (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)

theorem gridRate_cast_le_two {ε : ℚ} (he : 0 < ε) : (gridRate (step ε) : ℝ) ≤ 2 := by
  have h := parameter_margins (step_cast_pos he) (step_cast_le ε)
  simpa only [gridRate, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_one, Rat.cast_ofNat] using h.2.2.2.2.2.2.1

theorem parameter_budget {ε : ℚ} (he : 0 < ε) :
    (step ε : ℝ)^2 ≤ LemniscateParameterMargin.budget (parameters he) := by
  let t : ℝ := step ε
  have ht := step_cast_pos he
  have ht₁ := step_cast_le ε
  have hgap := (parameter_margins ht ht₁).2.2.2.2.2.2.2.2.2.2.2
  have hcast : ((min ε 1 : ℚ) : ℝ) = 128*t := by
    simp only [t, step, Rat.cast_div, Rat.cast_ofNat]
    ring
  unfold LemniscateParameterMargin.budget LemniscateParameterMargin.gap
  rw [le_div_iff₀ (by norm_num), le_min_iff]
  refine ⟨by change t^2 * 4 ≤ 1; nlinarith, ?_⟩
  change t^2 * 4 ≤ (2 + ((min ε 1 : ℚ) : ℝ)) *
    ((cutoffA (step ε) : ℝ) * (1-t^2) - (theta (step ε) : ℝ)) - (1-(theta (step ε) : ℝ))
  rw [hcast]
  simpa only [cutoffA, theta, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_one, Rat.cast_ofNat, ← show (step ε : ℝ) = t from rfl,
    mul_comm (4 : ℝ)] using hgap.le

/-- Integer powers of two with symbolic exponents in benchmark proof terms. -/
@[irreducible] def separationPower (n : ℕ) : ℕ := 2^n

theorem separationPower_eq (n : ℕ) : separationPower n = 2^n := by
  unfold separationPower
  rfl

/-- A natural majorant for the geometric separation factor, given by a power of two. -/
def separationParameter {ε : ℚ} (_he : 0 < ε) : ℕ :=
  separationPower ((2 * tupleLength ε + 20) * (8 * tupleLength ε + 40))

theorem separationParameter_eq {ε : ℚ} (he : 0 < ε) :
    separationParameter he = separationPower ((2 * tupleLength ε + 20) * (8 * tupleLength ε + 40)) :=
  rfl

private theorem step_inverse_le_length {ε : ℚ} (he : 0 < ε) :
    ((step ε : ℝ)^2)⁻¹ ≤ tupleLength ε := by
  let t : ℝ := step ε
  have ht : 0 < t := step_cast_pos he
  have ht₁ : t ≤ 1 := (step_cast_le ε).trans (by norm_num)
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (100000/(step ε)^8 : ℚ))
  push_cast at h
  have hm : ((⌈100000/(step ε)^8⌉₊ : ℕ) : ℝ) ≤ tupleLength ε := by
    exact_mod_cast (show ⌈100000/(step ε)^8⌉₊ ≤ tupleLength ε by
      unfold tupleLength dimensionHalf; omega)
  apply le_trans _ (h.trans hm)
  change (t^2)⁻¹ ≤ 100000 / t^8
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (pow_pos ht _) (pow_pos ht _)).2
  have hp : t^8 ≤ t^2 := by
    rw [show (8 : ℕ) = 2+6 by decide, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) (pow_le_one₀ ht.le ht₁)
  linarith [pow_nonneg ht.le 2]

set_option maxHeartbeats 1500000 in
theorem separation_le_parameter {ε : ℚ} (he : 0 < ε) :
    separation (baseData he) (sigma ε) ≤ separationParameter he := by
  let B := baseData he
  let m := tupleLength ε
  let s : ℝ := sigma ε
  let T : ℝ := (2 : ℝ)^(2*m+20)
  have hT : 4 ≤ T := by
    rw [show (4 : ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ 2*m+20)
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hml : (m : ℝ) + 3 ≤ T := by
    have h : m+3 ≤ 2^(m+3) := Nat.lt_two_pow_self.le
    have hr : (m : ℝ)+3 ≤ (2 : ℝ)^(m+3) := by exact_mod_cast h
    exact hr.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have ht : 0 < (B.theta : ℝ) := (parameters he).theta_pos
  have hθ : 1/2 ≤ (B.theta : ℝ) := by
    change (1/2 : ℝ) ≤ (theta (step ε) : ℝ)
    simp only [theta, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat]
    linarith [step_cast_le ε, sq_nonneg (step ε : ℝ)]
  have hb : 1/2 ≤ ((parameters he).B : ℝ) := hθ.trans (parameters he).theta_lt_A.le |>.trans
    (parameters he).A_lt_B.le
  have hn : 0 < (B.K : ℝ) := by exact_mod_cast B.K_pos
  have hn₁ : 1 ≤ (B.K : ℝ) := by exact_mod_cast B.K_pos
  have hw : 0 < (B.w0 : ℝ) := Rat.cast_pos.mpr B.w0_pos
  have hv : 0 < (B.v0 : ℝ) := Rat.cast_pos.mpr B.v0_pos
  have hw₁ : 1 ≤ (B.w0 : ℝ) := by
    change 1 ≤ (degreeWeight ε : ℝ)
    simp only [degreeWeight, Rat.cast_inv, Rat.cast_pow]
    apply (one_le_inv_iff₀).2
    exact ⟨pow_pos (parameters he).B_pos _, pow_le_one₀ (parameters he).B_pos.le (parameters he).B_lt_one.le⟩
  have hV : (B.v0 : ℝ) = 4*(B.K : ℝ)*(B.theta : ℝ)^m*(B.w0 : ℝ) := by
    change (jetWeight ε : ℝ) = 4 * ((gridSide ε ^ 2 : ℕ) : ℝ) *
      (theta (step ε) : ℝ)^m * (degreeWeight ε : ℝ)
    simp only [jetWeight, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Nat.cast_pow, Rat.cast_natCast]
    rfl
  have htilt : (B.w0 : ℝ) / (B.v0 : ℝ) ≤ (2 : ℝ)^m / 4 := by
    rw [hV]
    calc
      _ = (4 * (B.K : ℝ) * (B.theta : ℝ)^m)⁻¹ := by
        field_simp
      _ ≤ (4 * (1/2 : ℝ)^m)⁻¹ := by
        apply inv_anti₀ (by positivity)
        calc
          4 * (1/2 : ℝ)^m ≤ 4 * (B.theta : ℝ)^m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hθ _) (by norm_num)
          _ = 4 * 1 * (B.theta : ℝ)^m := by rw [mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn₁ (by norm_num)) (pow_nonneg ht.le _)
      _ = _ := by rw [mul_inv, ← inv_pow]; norm_num [div_eq_mul_inv, mul_comm]
  have hvT : (B.v0 : ℝ) ≤ T := by
    change (jetWeight ε : ℝ) ≤ T
    rw [(gridWeight_cast he).1]
    have h1 : squareDimensionV (parameters he).theta (parameters he).B (parameters he).C m
        ≤ 4 * (2 : ℝ)^m := by
      unfold squareDimensionV squareDimensionW
      have hK := squareDimensionK_le (parameters he).C (parameters he).C_pos.le m
      have hprod : ((squareDimensionK (parameters he).C m : ℕ) : ℝ) *
          ((parameters he).theta : ℝ)^m ≤ 1 := by
        exact (squareDimension_volume_lt_one _ _ (parameters he).theta_pos
          (parameters he).C_pos.le (parameters he).C_theta_lt_one _ (tupleLength_pos ε)).le
      have hB : (((parameters he).B : ℝ)^m)⁻¹ ≤ (2 : ℝ)^m := by
        have hlow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hb m
        have h := inv_anti₀ (by positivity : (0 : ℝ) < (1/2 : ℝ)^m) hlow
        rw [← inv_pow (1/2 : ℝ)] at h
        norm_num at h
        exact h
      have hh := mul_le_mul hprod hB (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [hh]
    exact h1.trans (by rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_add]; exact
      pow_le_pow_right₀ (by norm_num) (by omega))
  have hs_eq : s = (step ε : ℝ)^2 / (16 * ((m : ℝ)+1)) := by
    simp only [s, sigma, Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_add, Rat.cast_one, m]
  have hs : 0 < s := by rw [hs_eq]; positivity [step_cast_pos he]
  have hs₁ : s ≤ 1 := by
    rw [hs_eq]
    apply (div_le_one (by positivity)).2
    have h := step_cast_le ε
    nlinarith [mul_nonneg (step_cast_pos he).le (sub_nonneg.mpr h)]
  have hs_inv : s⁻¹ ≤ T := by
    have hm : (m : ℝ)+1 ≤ (2 : ℝ)^(m+1) := by
      exact_mod_cast (show m+1 < 2^(m+1) from Nat.lt_two_pow_self).le
    have hm' : (m : ℝ) ≤ (2 : ℝ)^(m+1) := by linarith
    rw [hs_eq, inv_div, div_eq_mul_inv]
    calc
      _ ≤ 16*(2 : ℝ)^(m+1)*(2 : ℝ)^(m+1) := by
        gcongr
        exact (step_inverse_le_length he).trans hm'
      _ ≤ T := by
        rw [show (16 : ℝ) = 2^4 by norm_num, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  let g : ℝ := LemniscateGrowthBudget.epsilon (sigma ε) B.w0 B.v0
  have hg : 0 < g := Rat.cast_pos.mpr (LemniscateGrowthBudget.epsilon_pos _ _ _
    (Rat.cast_pos.mp hs) B.w0_pos B.v0_pos)
  have hg_inv : g⁻¹ ≤ T^3 := by
    apply (inv_le_comm₀ hg (by positivity : 0 < T^3)).mpr
    change (T^3)⁻¹ ≤ ((LemniscateGrowthBudget.epsilon (sigma ε) B.w0 B.v0 : ℚ) : ℝ)
    simp only [LemniscateGrowthBudget.epsilon, Rat.cast_min, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_one]
    apply le_min
    · have hh := inv_anti₀ (inv_pos.mpr hs) (hs_inv.trans (le_self_pow₀ hT1 (by decide : 3 ≠ 0)))
      rwa [inv_inv] at hh
    · have hh : 2 * (1+s) * ((B.w0 : ℝ) / (B.v0 : ℝ)) ≤ T := by
        calc
          _ ≤ 2*(1+1)*((2 : ℝ)^m/4) := by gcongr
          _ = (2 : ℝ)^m := by ring
          _ ≤ T := pow_le_pow_right₀ (by norm_num) (by omega)
      have hh' : (2*(1+s)*(B.w0 : ℝ) / (s*(B.v0 : ℝ))) ≤ T^3 := by
        calc
          _ = (2*(1+s)*((B.w0 : ℝ)/(B.v0 : ℝ))) * s⁻¹ := by ring
          _ ≤ T*T := mul_le_mul hh hs_inv (inv_nonneg.mpr hs.le) hT0.le
          _ ≤ T^3 := by rw [← pow_two]; exact pow_le_pow_right₀ hT1 (by decide)
      have hp : 0 < s * (B.v0 : ℝ) / (2*(1+s)*(B.w0 : ℝ)) := by positivity
      have hinv := inv_anti₀ (inv_pos.mpr hp) (by simpa only [inv_div] using hh' :
        (s * (B.v0 : ℝ) / (2*(1+s)*(B.w0 : ℝ)))⁻¹ ≤ T^3)
      rwa [inv_inv] at hinv
  have hs3 : s⁻¹ ≤ T^3 := hs_inv.trans (le_self_pow₀ hT1 (by decide : 3 ≠ 0))
  have hsep (j : ℕ) (hj : j ≤ m+1) {u : ℚ} (hu : 0 < u)
      (huT : (u : ℝ)⁻¹ ≤ T^3) :
      (separationConstant j u : ℝ) ≤ T^(6*(m+3)+1) := by
    have hju : ((j : ℝ)+2) ≤ T := (by exact_mod_cast (show j+2 ≤ m+3 by omega) :
      (j : ℝ)+2 ≤ (m : ℝ)+3).trans hml
    have hmj : j+2 ≤ m+3 := by omega
    have hj0 : 0 ≤ (j : ℝ)+2 := by positivity
    have hterm : 1 + ((j : ℝ)+2) / (u : ℝ) ≤ T^5 := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ 1 + T * T^3 := add_le_add le_rfl
          (mul_le_mul hju huT (inv_nonneg.mpr (Rat.cast_pos.mpr hu).le) hT0.le)
        _ = 1 + T^4 := by rw [← pow_succ']
        _ ≤ T^5 := by
          rw [pow_succ' T 4]
          have h := mul_le_mul_of_nonneg_right hT (pow_nonneg hT0.le 4)
          have h' := one_le_pow₀ hT1 (n := 4)
          linarith only [h,h']
    rw [LemniscateComparisonConstant.separationConstant_cast]
    calc
      _ ≤ T * T^(m+3) * (T^5)^(m+3) := by
        have h1 := (pow_le_pow_left₀ hj0 hju (j+2)).trans (pow_le_pow_right₀ hT1 hmj)
        have h2 := (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ((j : ℝ)+2) / (u : ℝ)) hterm (j+2)).trans
          (pow_le_pow_right₀ (one_le_pow₀ hT1) hmj)
        exact mul_le_mul (mul_le_mul (by linarith) h1 (pow_nonneg hj0 _) hT0.le) h2
          (by positivity) (by positivity)
      _ = T^1 * T^(m+3) * T^(5*(m+3)) := by rw [pow_one, pow_mul T 5 (m+3)]
      _ = _ := by
        rw [← pow_add T 1 (m+3), ← pow_add T (1+(m+3)) (5*(m+3))]
        congr 1
        omega
  have hC : (LemniscateComparisonConstant.constant B (sigma ε) : ℝ) ≤ T^(6*(m+3)+4) := by
    unfold LemniscateComparisonConstant.constant
    push_cast
    have hA := hsep m (by omega) (Rat.cast_pos.mp hs) hs3
    have hG := hsep (m+1) le_rfl (Rat.cast_pos.mp hg) hg_inv
    have hp : (2 : ℝ)^(m+3) ≤ T := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ T^(6*(m+3)+1) + (T*T) * T^(6*(m+3)+1) := by
        apply add_le_add hA
        have hg0 : (0 : ℝ) ≤ separationConstant (m+1) (LemniscateGrowthBudget.epsilon
            (sigma ε) B.w0 B.v0) := (Rat.cast_pos.mpr (separationConstant_pos _ _ (Rat.cast_pos.mp hg))).le
        apply mul_le_mul _ hG hg0 (mul_nonneg hT0.le hT0.le)
        exact mul_le_mul (by linarith) hp (by positivity) hT0.le
      _ ≤ T^(6*(m+3)+4) := by
        have hh : 1 + T*T ≤ T^3 := by
          have ht' := mul_le_mul_of_nonneg_right hT (sq_nonneg T)
          nlinarith
        have heq : 6*(m+3)+4 = 3+(6*(m+3)+1) := by omega
        calc
          _ = (1 + T*T) * T^(6*(m+3)+1) := by ring
          _ ≤ T^3 * T^(6*(m+3)+1) :=
            mul_le_mul_of_nonneg_right hh (pow_nonneg hT0.le _)
          _ = _ := by rw [← pow_add, ← heq]
  have hθT : (1 : ℝ) / (B.theta : ℝ) ≤ T :=
    (show (1 : ℝ) / (B.theta : ℝ) ≤ 2 from (div_le_iff₀ ht).2 (by linarith)).trans (by linarith)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [separation_cast]
  unfold PiExponentApprox.weightSeparationFactor
  rw [min_eq_right hw₁, div_one]
  have hmax : max 1 (max (B.v0 : ℝ) (1/(B.theta : ℝ))) ≤ T :=
    max_le hT1 (max_le hvT hθT)
  calc
    _ ≤ T^(6*(m+3)+4) * T^(m+1) := by
      apply mul_le_mul hC _ (by positivity) (pow_nonneg hT0.le _)
      exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hmax _
    _ ≤ T^(8*m+40) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hT1 (by omega)
    _ = (separationParameter he : ℝ) := by
      simp only [separationParameter, separationPower_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, T, m]

theorem explicit_volume_margins {ε : ℚ} (he : 0 < ε) :
    let B := baseData he
    let s := sigma ε
    0 < s ∧
      (1 + 3 * s) ^ (B.m + 1) * (B.K * (B.w0 / B.v0) * B.theta ^ B.m) < 1 ∧
      (1 + 3 * s) ^ B.m * (B.K * B.theta ^ B.m) < 1 ∧
      (1 + s) * B.theta < 1 := by
  let t : ℝ := step ε
  let B := baseData he
  let m := B.m
  let s : ℝ := sigma ε
  have ht : 0 < t := step_cast_pos he
  have ht₁ : t ≤ 1 / 128 := step_cast_le ε
  obtain ⟨hθ, _, _, _, _, hC, _, _, _, _, hCθ, _⟩ := parameter_margins ht ht₁
  have hm : 0 < m := B.m_pos
  have hs_eq : s = t^2 / (16 * ((m : ℝ)+1)) := by simp [s, m, B, sigma, t]
  have hs : 0 < s := by rw [hs_eq]; positivity
  have hs₁ : 3*s < t^2 := by
    rw [hs_eq, ← mul_div_assoc]
    apply (div_lt_iff₀ (show 0 < 16 * ((m : ℝ)+1) by positivity)).2
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg t)]
  have heS : (1 + 3*s)^ (m+1) < 4 := by
    calc
      _ ≤ Real.exp (3*s) ^ (m+1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3*s)]) _
      _ = Real.exp (((m : ℝ)+1) * (3*s)) := by rw [← Real.exp_nat_mul, Nat.cast_succ]
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [hs_eq]
        have heq : ((m : ℝ)+1) * (3 * (t^2 / (16 * ((m : ℝ)+1)))) = 3*t^2/16 := by
          field_simp
        rw [heq]
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
      _ < 4 := Real.exp_one_lt_three.trans (by norm_num)
  have hv := volume_eq he
  change ((B.K : ℚ) * (B.w0 / B.v0) * B.theta^m) = 1/4 at hv
  have hθC : 0 < (gridRate (step ε) : ℝ) * (B.theta : ℝ) := by
    exact mul_pos (parameters he).C_pos (parameters he).theta_pos
  have hCθ' : (1 + t^2) * (gridRate (step ε) : ℝ) * (B.theta : ℝ) ≤ 1 := by
    simp only [gridRate, B, theta, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, ← show (step ε : ℝ) = t from rfl]
    simpa only [mul_assoc] using hCθ
  have hK : (B.K : ℝ) ≤ (gridRate (step ε) : ℝ)^m := by
    change (((gridSide ε)^2 : ℕ) : ℝ) ≤ _ ^ tupleLength ε
    rw [(gridWeight_cast he).2.2]
    exact squareDimensionK_le _ (parameters he).C_pos.le _
  have hθ' : 0 < (B.theta : ℝ) := (parameters he).theta_pos
  have hfm : (1 + 3*s) ^ m * ((B.K : ℝ) * (B.theta : ℝ)^m) < 1 := by
    calc
      _ ≤ ((1 + 3*s) * ((gridRate (step ε) : ℝ) * (B.theta : ℝ)))^m := by
        simp only [mul_pow]
        gcongr
      _ < 1 := by
        apply pow_lt_one₀ (by positivity) _ hm.ne'
        have hh := mul_lt_mul_of_pos_right (show 1 + 3*s < 1 + t^2 by linarith) hθC
        linarith only [hh, hCθ']
  have hr : (1 + s) * (B.theta : ℝ) < 1 := by
    have hc : (1 : ℝ) ≤ (gridRate (step ε) : ℝ) := (parameters he).one_lt_C.le
    have hb : (1 + t^2) * (B.theta : ℝ) ≤ 1 := by
      have hh : (1 + t^2) * (B.theta : ℝ) ≤ (1 + t^2) * ((gridRate (step ε) : ℝ) * B.theta) := by
        gcongr
        exact le_mul_of_one_le_left hθ'.le hc
      linarith only [hh, hCθ']
    exact (mul_lt_mul_of_pos_right (show 1 + s < 1 + t^2 by linarith) hθ').trans_le hb
  refine ⟨Rat.cast_pos.mp hs, ?_, ?_, ?_⟩
  · change (1 + 3 * sigma ε) ^ (m + 1) * ((B.K : ℚ) * (B.w0 / B.v0) * B.theta^m) < 1
    rw [hv]
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    change (1 + 3*s)^(m+1) * (1/4 : ℝ) < 1
    linarith
  · apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    simpa only [s, m, B, Nat.cast_pow] using hfm
  · apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hr
private theorem log_two_bounds : (1/2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  exact ⟨(by norm_num : (1/2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9,
    Real.log_two_lt_d9.trans (by norm_num)⟩

theorem lcm_bound : Arithmetic.lcmConstant ≤ 6 := by
  unfold Arithmetic.lcmConstant
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith [log_two_bounds.2]

private theorem scalar_margins {ε : ℚ} (he : 0 < ε) :
    let P := parameters he
    let B := baseData he
    ((Arithmetic.lcmConstant / (B.theta : ℝ)) * (B.m : ℝ) + Real.log 2) /
        (B.v0 : ℝ) + 1000 * (B.K : ℝ) / (B.w0 : ℝ) <
      LemniscateParameterMargin.budget P ∧
    3 < collisionConstant * (P.eta ^ 2 * (B.K : ℝ) * (B.theta : ℝ) ^ B.m /
      (((B.m : ℝ) + 1) * (B.v0 : ℝ) * (P.A : ℝ) ^ B.m)) := by
  let P := parameters he
  let B := baseData he
  let t : ℝ := step ε
  let s := t^2
  let m := tupleLength ε
  have ht : 0 < t := step_cast_pos he
  have ht₁ : t ≤ 1/128 := step_cast_le ε
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by dsimp [s]; nlinarith
  have hm : 0 < (m : ℝ) := by exact_mod_cast tupleLength_pos ε
  have hθlo : 1/2 ≤ (P.theta : ℝ) := by
    change (1/2 : ℝ) ≤ (theta (step ε) : ℝ)
    simp only [theta, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one,
      Rat.cast_pow]
    nlinarith
  obtain ⟨_, _, _, _, _, hC, _, hBA, hCθB, hCB, _, _⟩ := parameter_margins ht ht₁
  have hbudget : s ≤ LemniscateParameterMargin.budget P := parameter_budget he
  have hg := dimension_margins he
  change 10000 * ((m : ℝ)+1) / s^2 < (1+s)^m at hg
  have hg' := (div_lt_iff₀ (pow_pos hs _)).mp hg
  have hg₄ : 4 ≤ (1+s)^m := by
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs₁ (n := 2))
      (pow_nonneg (by positivity : 0 ≤ 1+s) m)
    linarith only [hg', h, hm]
  have hpc : 1+s ≤ (P.C : ℝ) := by
    simpa only [P, parameters, gridRate, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, s, ← show (step ε : ℝ) = t from rfl] using hC
  have hfloor := hg₄.trans (pow_le_pow_left₀ (by positivity) hpc m)
  have hge : (1+s)^m ≤ (P.C * (P.theta : ℝ) / (P.B : ℝ))^m := by
    apply pow_le_pow_left₀ (by positivity)
    apply (le_div_iff₀ P.B_pos).2
    simpa only [P, parameters, cutoffB, theta, gridRate, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, s, ← show (step ε : ℝ) = t from rfl] using hCθB
  have hcw : (P.C * (P.B : ℝ))^m ≤ ((1+s)^m)⁻¹ := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (mul_nonneg P.C_pos.le P.B_pos.le)
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity)).2
    simpa only [P, parameters, cutoffB, gridRate, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, s, mul_comm, ← show (step ε : ℝ) = t from rfl] using hCB
  have hratio : (1+s)^m ≤ (P.B / (P.A : ℝ))^m := by
    apply pow_le_pow_left₀ (by positivity)
    apply (le_div_iff₀ P.A_pos).2
    simpa only [P, parameters, cutoffA, cutoffB, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
      Rat.cast_one, s, ← show (step ε : ℝ) = t from rfl] using hBA
  obtain ⟨hV,hW,hK⟩ := gridWeight_cast he
  have hv : (1+s)^m ≤ (B.v0 : ℝ) := by
    change _ ≤ (jetWeight ε : ℝ)
    rw [hV]
    exact hge.trans (squareDimensionV_geometric_lower _ _ _ P.theta_pos P.B_pos P.C_pos.le m hfloor)
  have hkw : (B.K : ℝ) / (B.w0 : ℝ) ≤ ((1+s)^m)⁻¹ := by
    change (((gridSide ε)^2 : ℕ) : ℝ) / (degreeWeight ε : ℝ) ≤ _
    rw [hW,hK]
    exact (squareDimensionK_div_W_le _ _ P.B_pos P.C_pos.le m).trans hcw
  have hθ : (B.theta : ℝ) = (P.theta : ℝ) := rfl
  have hw : 0 < (B.w0 : ℝ) := by exact_mod_cast B.w0_pos
  have hsmall : (12 * (m : ℝ) + 1001) / (1+s)^m < s := by
    apply (div_lt_iff₀ (by positivity)).2
    have hh : (1+s)^m * s^2 ≤ s * (1+s)^m := by
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hs.le hs₁) (pow_nonneg (show 0 ≤ 1+s by positivity) m)
      linarith
    linarith only [hg',hh,hm]
  refine ⟨?_, ?_⟩
  · apply lt_of_lt_of_le _ hbudget
    have hL : Arithmetic.lcmConstant / (B.theta : ℝ) ≤ 12 :=
      (div_le_iff₀ P.theta_pos).mpr (by linarith [lcm_bound])
    have hnum : (Arithmetic.lcmConstant / (B.theta : ℝ)) * m + Real.log 2 ≤
        12*(m : ℝ)+1 := by
      linarith [mul_le_mul_of_nonneg_right hL hm.le, log_two_bounds.2]
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 12*(m : ℝ)+1 by positivity)
      (pow_pos (show 0 < 1+s by positivity) _) hv
    have h2 := mul_le_mul_of_nonneg_left hkw (by norm_num : (0 : ℝ) ≤ 1000)
    change (Arithmetic.lcmConstant / (B.theta : ℝ) * m + Real.log 2) / (B.v0 : ℝ) +
      1000 * (B.K : ℝ) / (B.w0 : ℝ) < s
    rw [mul_div_assoc 1000]
    have h3 := div_le_div_of_nonneg_right hnum (show 0 ≤ (B.v0 : ℝ) by exact_mod_cast B.v0_pos.le)
    rw [← div_eq_mul_inv] at h2
    apply (add_le_add (h3.trans h1) h2).trans_lt
    convert hsmall using 1
    ring
  · have hCeq := squareDimension_collision_identity P.theta P.A P.B P.C P.eta
      P.theta_pos P.A_pos P.B_pos P.one_lt_C.le m
    change 3 < collisionConstant * (P.eta^2 * (B.K : ℝ) * (P.theta : ℝ)^m /
      (((m : ℝ)+1) * (jetWeight ε : ℝ) * (P.A : ℝ)^m))
    change (B.K : ℝ) = squareDimensionK P.C m at hK
    rw [hK,hV,hCeq,collisionConstant]
    have heq : P.eta = s := rfl
    rw [heq]
    have h := mul_le_mul_of_nonneg_left hratio (sq_nonneg s)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hh : 24 < s^2 * (P.B / (P.A : ℝ))^m / (4*((m : ℝ)+1)) := by
      apply (lt_div_iff₀ (by positivity)).2
      linarith only [hg', h, hm]
    have hp := mul_lt_mul'' (show (1/8 : ℝ) < Real.log 2 / 4 by linarith [log_two_bounds.1]) hh
      (by norm_num : 0 ≤ (1/8 : ℝ)) (by norm_num : 0 ≤ (24 : ℝ))
    norm_num at hp
    exact hp


noncomputable abbrev scalarData {ε : ℚ} (he : 0 < ε) :
    ScalarData (2 + ((min ε 1 : ℚ) : ℝ)) 1000 :=
  ⟨baseData he, gridSide ε, rfl, parameters he, rfl,
    (scalar_margins he).1, (scalar_margins he).2⟩

set_option maxHeartbeats 1200000 in
theorem label_margins {ε : ℚ} (he : 0 < ε) :
    let d := scalarData he
    (((d.B.m : ℝ) + 1) * (d.B.v0 : ℝ) / (d.B.w0 : ℝ) *
      ((d.P.A : ℝ) / (d.B.theta : ℝ)) ^ d.B.m < d.P.eta) ∧
    (((d.B.m : ℝ) + 1) / (d.B.K : ℝ) *
      ((d.P.A : ℝ) / (d.B.theta : ℝ)) ^ d.B.m < d.P.eta) := by
  let d := scalarData he
  let P := d.P
  let t : ℝ := step ε
  let s := t^2
  let m := tupleLength ε
  have ht : 0 < t := step_cast_pos he
  have ht₁ : t ≤ 1/128 := step_cast_le ε
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by dsimp [s]; nlinarith
  have hm : 0 < (m : ℝ) := by exact_mod_cast tupleLength_pos ε
  have hθ : 0 < (P.theta : ℝ) := P.theta_pos
  obtain ⟨_, _, _, _, _, hC, _, _, hCθB, hCB, _, _⟩ := parameter_margins ht ht₁
  have hPC : 1+s ≤ (P.C : ℝ) := by
    change 1+s ≤ (gridRate (step ε) : ℝ)
    simpa only [gridRate, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat, s, ← show (step ε : ℝ) = t from rfl] using hC
  have hCB' : (1+s) * ((P.C : ℝ)* P.B) ≤ 1 := by
    change _ * ((gridRate (step ε) : ℝ)* (cutoffB (step ε) : ℝ)) ≤ _
    simpa only [gridRate, cutoffB, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat, s, ← show (step ε : ℝ) = t from rfl] using hCB
  have hBC' : (1+s) * (P.B : ℝ) ≤ (P.C : ℝ) * P.theta := by
    change _ * (cutoffB (step ε) : ℝ) ≤ (gridRate (step ε) : ℝ) * (theta (step ε) : ℝ)
    simpa only [gridRate, cutoffB, theta, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat, s, ← show (step ε : ℝ) = t from rfl] using hCθB
  have hg := dimension_margins he
  change 10000 * ((m : ℝ)+1) / s^2 < (1+s)^m at hg
  have hg' := (div_lt_iff₀ (pow_pos hs _)).mp hg
  have hmarg : 4 * ((m : ℝ)+1) * ((1+s)^m)⁻¹ < s := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hs.le hs₁) (pow_nonneg (show 0 ≤ 1+s by positivity) m)
    nlinarith only [hg',hh,hm]
  have hf : 4 ≤ (P.C : ℝ)^m := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs₁ (n := 2))
      (pow_nonneg (by positivity : 0 ≤ 1+s) m)
    exact (show 4 ≤ (1+s)^m by linarith only [hg',hh,hm]).trans
      (pow_le_pow_left₀ (by positivity) hPC _)
  have hKₘ : (P.C : ℝ)^m ≤ 4 * (d.B.K : ℝ) := by
    change _ ≤ 4 * (((gridSide ε)^2 : ℕ) : ℝ)
    rw [(gridWeight_cast he).2.2]
    exact pow_le_four_squareDimensionK _ P.C_pos.le _ hf
  have hK : (d.B.K : ℝ) ≤ (P.C : ℝ)^m := by
    change (((gridSide ε)^2 : ℕ) : ℝ) ≤ _
    rw [(gridWeight_cast he).2.2]
    exact squareDimensionK_le _ P.C_pos.le _
  have hprod : ((P.C : ℝ) * P.A)^m ≤ ((1+s)^m)⁻¹ := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (mul_nonneg P.C_pos.le P.A_pos.le)
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left P.A_lt_B.le P.C_pos.le) (show 0 ≤ 1+s by positivity)
    linarith only [hh, hCB']
  have hquo : ((P.A : ℝ) / (P.C * (P.theta : ℝ)))^m ≤ ((1+s)^m)⁻¹ := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (div_nonneg P.A_pos.le (mul_nonneg P.C_pos.le hθ.le))
    apply (div_le_iff₀ (mul_pos P.C_pos hθ)).2
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left P.A_lt_B.le (show 0 ≤ 1+s by positivity)
    linarith only [hh,hBC']
  have hV : (d.B.v0 : ℝ) =
      4 * (d.B.K : ℝ) * (P.theta : ℝ)^m * (d.B.w0 : ℝ) := by
    change (jetWeight ε : ℝ) =
      4 * (((gridSide ε)^2 : ℕ) : ℝ) * (theta (step ε) : ℝ)^tupleLength ε * (degreeWeight ε : ℝ)
    simp only [jetWeight, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Nat.cast_pow, Rat.cast_natCast]
  have hw : (d.B.w0 : ℝ) ≠ 0 := by exact_mod_cast d.B.w0_pos.ne'
  have hKp : 0 < (d.B.K : ℝ) := by exact_mod_cast d.B.K_pos
  change ((m : ℝ)+1) * (d.B.v0 : ℝ) / (d.B.w0 : ℝ) * ((P.A : ℝ)/(P.theta : ℝ))^m < s ∧
      ((m : ℝ)+1) / (d.B.K : ℝ) * ((P.A : ℝ)/(P.theta : ℝ))^m < s
  constructor
  · calc
      _ = 4 * ((m : ℝ)+1) * (d.B.K : ℝ) * (P.A : ℝ)^m := by
        rw [hV, div_pow]
        field_simp
      _ ≤ 4 * ((m : ℝ)+1) * (P.C : ℝ)^m * (P.A : ℝ)^m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity))
          (pow_nonneg P.A_pos.le _)
      _ = 4 * ((m : ℝ)+1) * ((P.C : ℝ) * P.A)^m := by rw [mul_pow]; ring
      _ ≤ 4 * ((m : ℝ)+1) * ((1+s)^m)⁻¹ := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ < s := hmarg
  · calc
      _ = ((m : ℝ)+1) * (1 / (d.B.K : ℝ)) * ((P.A : ℝ)/(P.theta : ℝ))^m := by ring
      _ ≤ ((m : ℝ)+1) * (4 / (P.C : ℝ)^m) * ((P.A : ℝ)/(P.theta : ℝ))^m := by
        have hdiv : (1 : ℝ) / (d.B.K : ℝ) ≤ 4 / (P.C : ℝ)^m :=
          (div_le_div_iff₀ hKp (pow_pos P.C_pos _)).2 (by simpa only [one_mul] using hKₘ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity))
          (pow_nonneg (div_nonneg P.A_pos.le hθ.le) _)
      _ = 4 * ((m : ℝ)+1) * ((P.A : ℝ) / ((P.C : ℝ) * P.theta))^m := by
        rw [div_pow (P.A : ℝ) (P.theta : ℝ), div_pow (P.A : ℝ) ((P.C : ℝ)*(P.theta : ℝ)), mul_pow]
        ring
      _ ≤ 4 * ((m : ℝ)+1) * ((1+s)^m)⁻¹ := mul_le_mul_of_nonneg_left hquo (by positivity)
      _ < s := hmarg

end LemniscateDyadic.SiegelLandau
