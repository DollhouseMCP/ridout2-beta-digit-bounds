import LemniscateDyadic.QuadraticOrder
import Mathlib.Algebra.Order.Round
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Projective height in the two real embeddings of ℚ(√2).
Coprime integral coordinates are obtained by Euclidean division in ℤ[√2]. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

private def quotient (x y : IntSqrtTwo) : IntSqrtTwo :=
  ⟨round ((x * star y).re / (y.norm : ℝ)), round ((x * star y).im / (y.norm : ℝ))⟩

private theorem norm_remainder_lt (x y : IntSqrtTwo) (hy : y ≠ 0) :
    (x - y * quotient x y).norm.natAbs < y.norm.natAbs := by
  let z := x * star y
  let n : ℝ := y.norm
  let c := quotient x y
  let r := x - y * c
  have hn : n ≠ 0 := by
    simp only [n, Int.cast_ne_zero, ne_eq, Zsqrtd.norm_eq_zero two_nonsquare]
    exact hy
  have he : r * star y = z - (y.norm : IntSqrtTwo) * c := by
    dsimp only [r, z]
    rw [sub_mul, Zsqrtd.norm_eq_mul_conj]
    ring
  let u := (z.re : ℝ) / n - (c.re : ℝ)
  let v := (z.im : ℝ) / n - (c.im : ℝ)
  have hu : |u| ≤ 1 / 2 := abs_sub_round _
  have hv : |v| ≤ 1 / 2 := abs_sub_round _
  have hu' : u ^ 2 ≤ (1 : ℝ) / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hu
    norm_num [sq_abs] at h ⊢
    exact h
  have hv' : v ^ 2 ≤ (1 : ℝ) / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hv
    norm_num [sq_abs] at h ⊢
    exact h
  have e₁ : ((r * star y).re : ℝ) = n * u := by
    rw [he]
    simp [u, n, mul_sub, mul_div_cancel₀ _ hn, mul_comm]
  have e₂ : ((r * star y).im : ℝ) = n * v := by
    rw [he]
    simp [v, n, mul_sub, mul_div_cancel₀ _ hn]
  have e₃ : (r.norm : ℝ) * n = n ^ 2 * (u ^ 2 - 2 * v ^ 2) := by
    calc
      _ = ((r * star y).norm : ℝ) := by simp [n, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
      _ = _ := by
        rw [Zsqrtd.norm_def]
        push_cast
        rw [e₁, e₂]
        ring
  have e₄ : (r.norm : ℝ) = n * (u ^ 2 - 2 * v ^ 2) := by
    apply mul_right_cancel₀ hn
    convert e₃ using 1
    ring
  have hb : |u ^ 2 - 2 * v ^ 2| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  have hf : |(r.norm : ℝ)| < |n| := by
    rw [e₄, abs_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hb (abs_pos.mpr hn)
  exact_mod_cast (show (r.norm.natAbs : ℝ) < y.norm.natAbs by
    simpa only [n, Nat.cast_natAbs, Int.cast_abs] using hf)

instance intSqrtTwoEuclidean : EuclideanDomain IntSqrtTwo where
  quotient := quotient
  remainder x y := x - y * quotient x y
  quotient_zero x := by simp [quotient]; rfl
  quotient_mul_add_remainder_eq x y := by ring
  r := (measure (Int.natAbs ∘ Zsqrtd.norm)).rel
  r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
  remainder_lt := norm_remainder_lt
  mul_left_not_lt x y hy := by
    change ¬ (x * y).norm.natAbs < x.norm.natAbs
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    have h : 1 ≤ y.norm.natAbs := Nat.one_le_iff_ne_zero.mpr
      (fun he => hy ((Zsqrtd.norm_eq_zero two_nonsquare y).1 (Int.natAbs_eq_zero.mp he)))
    exact not_lt_of_ge (Nat.le_mul_of_pos_right _ h)

/-- The first real image of a projective pair. -/
def quotientValue (x y : IntSqrtTwo) : ℝ := realEmbedding x / realEmbedding y

/-- The second real image of a projective pair. -/
def conjugateValue (x y : IntSqrtTwo) : ℝ := realConjugate x / realConjugate y

/-- The product of the two archimedean coordinate maxima. For coprime
coordinates this is the relative multiplicative height, without a square
root. -/
def coordinateHeight (x y : IntSqrtTwo) : ℝ :=
  max |realEmbedding x| |realEmbedding y| * max |realConjugate x| |realConjugate y|

/-- Relative multiplicative height with the common ideal factor divided out.
The divisor is the absolute norm of a generator of the common ideal. -/
def relativeHeight (x y : IntSqrtTwo) : ℝ :=
  coordinateHeight x y / |((EuclideanDomain.gcd x y).norm : ℝ)|

theorem coordinateHeight_mul (g x y : IntSqrtTwo) :
    coordinateHeight (g * x) (g * y) = |(g.norm : ℝ)| * coordinateHeight x y := by
  simp only [coordinateHeight, map_mul, abs_mul]
  rw [← mul_max_of_nonneg _ _ (abs_nonneg (realEmbedding g)),
    ← mul_max_of_nonneg _ _ (abs_nonneg (realConjugate g))]
  rw [mul_mul_mul_comm, ← abs_mul, realEmbedding_mul_conjugate]

theorem exists_coprime_pair (x y : IntSqrtTwo) (hy : y ≠ 0) :
    ∃ (a b : IntSqrtTwo), b ≠ 0 ∧ IsCoprime a b ∧
      quotientValue x y = quotientValue a b ∧ relativeHeight x y = coordinateHeight a b := by
  let g := EuclideanDomain.gcd x y
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left x y
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right x y
  change x = g * a at ha
  change y = g * b at hb
  have hg : g ≠ 0 := fun h => hy (by simp [hb, h])
  have hb' : b ≠ 0 := fun h => hy (by simp [hb, h])
  have hgn : (g.norm : ℝ) ≠ 0 := by
    simp only [Int.cast_ne_zero, ne_eq, Zsqrtd.norm_eq_zero two_nonsquare]
    exact hg
  refine ⟨a, b, hb', ⟨EuclideanDomain.gcdA x y, EuclideanDomain.gcdB x y, ?_⟩, ?_, ?_⟩
  · have h := EuclideanDomain.gcd_eq_gcd_ab x y
    change g = _ at h
    have hh := congrArg₂ (fun u v : IntSqrtTwo =>
      u * EuclideanDomain.gcdA x y + v * EuclideanDomain.gcdB x y) ha hb
    have h' := h.trans hh
    apply mul_left_cancel₀ hg
    linear_combination -h'
  · have hge : realEmbedding g ≠ 0 := fun h =>
      hg (realEmbedding_injective (h.trans (map_zero realEmbedding).symm))
    rw [quotientValue, ha, hb, map_mul, map_mul, mul_div_mul_left _ _ hge]
    rfl
  · unfold relativeHeight
    change coordinateHeight x y / |(g.norm : ℝ)| = _
    rw [ha, hb, coordinateHeight_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hgn)]

theorem relativeHeight_of_coprime {x y : IntSqrtTwo} (h : IsCoprime x y) :
    relativeHeight x y = coordinateHeight x y := by
  obtain ⟨a, b, h⟩ := h
  let g := EuclideanDomain.gcd x y
  have hg : g ∣ (1 : IntSqrtTwo) := h ▸
    dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left x y) a)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right x y) b)
  have hn := Zsqrtd.norm_eq_one_iff.mpr (isUnit_of_dvd_one hg)
  have he : |(g.norm : ℝ)| = 1 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hn]
    norm_num
  change coordinateHeight x y / |(g.norm : ℝ)| = _
  rw [he, div_one]

/-- For a written rational denominator this automatically removes the common
ideal factor, even when the denominator has split prime divisors. -/
def tripleHeight (a b : ℤ) (q : ℕ) : ℝ :=
  relativeHeight (⟨a, b⟩ : IntSqrtTwo) (q : IntSqrtTwo)

private theorem coordinateHeight_eq_of_coprime {x y a b : IntSqrtTwo}
    (hy : y ≠ 0) (hb : b ≠ 0) (hxy : IsCoprime x y) (hab : IsCoprime a b)
    (h : quotientValue x y = quotientValue a b) :
    coordinateHeight x y = coordinateHeight a b := by
  have hn (z : IntSqrtTwo) (hz : z ≠ 0) : realEmbedding z ≠ 0 :=
    fun he => hz (realEmbedding_injective (he.trans (map_zero realEmbedding).symm))
  have hcross : x * b = a * y := by
    apply realEmbedding_injective
    simp only [map_mul]
    exact (div_eq_div_iff (hn y hy) (hn b hb)).mp h
  obtain ⟨u, v, huv⟩ := hab
  let g := u * x + v * y
  have hx : x = g * a := by
    dsimp only [g]
    linear_combination -x * huv + v * hcross
  have hy' : y = g * b := by
    dsimp only [g]
    linear_combination -y * huv - u * hcross
  obtain ⟨r, s, hrs⟩ := hxy
  have hunit : IsUnit g := by
    apply isUnit_of_dvd_one
    refine ⟨r * a + s * b, ?_⟩
    rw [hx, hy'] at hrs
    linear_combination -hrs
  have hn' := Zsqrtd.norm_eq_one_iff.mpr hunit
  have he : |(g.norm : ℝ)| = 1 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hn']
    norm_num
  rw [hx, hy', coordinateHeight_mul, he, one_mul]

/-- The relative height depends only on the represented field element. -/
theorem relativeHeight_eq_of_quotientValue_eq {x y a b : IntSqrtTwo}
    (hy : y ≠ 0) (hb : b ≠ 0)
    (h : quotientValue x y = quotientValue a b) : relativeHeight x y = relativeHeight a b := by
  obtain ⟨x', y', hy', hxy, hxyv, hxyH⟩ := exists_coprime_pair x y hy
  obtain ⟨a', b', hb', hab, habv, habH⟩ := exists_coprime_pair a b hb
  rw [hxyH, habH]
  exact coordinateHeight_eq_of_coprime hy' hb' hxy hab (hxyv.symm.trans (h.trans habv))

/-- Relative height on rational points is the square of the rational height. -/
theorem tripleHeight_rational (a : ℤ) (q : ℕ) (h : IsCoprime a (q : ℤ)) :
    tripleHeight a 0 q = (max |(a : ℝ)| (q : ℝ)) ^ 2 := by
  have hc : IsCoprime (a : IntSqrtTwo) (q : IntSqrtTwo) := by
    have hc := h.map (Int.castRingHom IntSqrtTwo)
    change IsCoprime (a : IntSqrtTwo) ((q : ℤ) : IntSqrtTwo) at hc
    simpa only [Int.cast_natCast] using hc
  change relativeHeight (a : IntSqrtTwo) (q : IntSqrtTwo) = _
  rw [relativeHeight_of_coprime hc]
  simp only [coordinateHeight, map_intCast, map_natCast, abs_of_nonneg (show 0 ≤ (q : ℝ) from Nat.cast_nonneg q), pow_two]

end LemniscateDyadic.Quadratic
