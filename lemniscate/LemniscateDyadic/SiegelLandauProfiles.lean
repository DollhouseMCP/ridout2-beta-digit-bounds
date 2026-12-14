import LemniscateDyadic.SiegelLandau
import LemniscateDyadic.Profiles
import Mathlib.Data.Finset.Sort

noncomputable section

namespace LemniscateDyadic.SiegelLandau

open Filter MeasureTheory QuadraticPi OAI OAI.PiExponent SeparatedWeightPA PAWeightGeometry
open LemniscateDataConstruction LemniscateExponentConditional LemniscateInterpolationMatrix FinitePrimes
open scoped BigOperators

def profileStep (ε : ℚ) : ℚ := min ε 1 / 2
def binResolution (S : Finset ℕ) (ε : ℚ) : ℕ := ⌈(8 * (S.card + 1 : ℚ)) / min ε 1⌉₊ + 1

/-- There are two valuation coordinates per member of the given finite set. -/
def binCount (S : Finset ℕ) (ε : ℚ) : ℕ :=
  (2 * binResolution S ε + 1) ^ (2 * S.card)

abbrev profileTupleLength (S : Finset ℕ) (ε : ℚ) : ℕ :=
  binCount S ε * tupleLength (profileStep ε)

def profileMinWeight (ε : ℚ) : ℕ :=
  minWeight (profileStep ε) + ⌈6 / min ε 1⌉₊ + 4

theorem profileStep_pos {ε : ℚ} (he : 0 < ε) : 0 < profileStep ε :=
  div_pos (lt_min he (by norm_num)) (by norm_num)

private theorem threshold_characterization {m : ℕ} (D : ℚ) (w : Fin m → ℚ) :
    AboveThresholds (successiveThresholds m D) w ↔
      ∀ i, 1 < w i ∧ D * (∏ j : Fin i.val, w ⟨j, j.isLt.trans i.isLt⟩) < w i := by
  have he (i : Fin m) :
      ∏ j ∈ Finset.range (i.val+1), extendedWeights (previousWeights w i) j =
        ∏ j : Fin i.val, w ⟨j,j.isLt.trans i.isLt⟩ := by
    rw [Finset.prod_range_succ', extendedWeights_zero, mul_one, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    simp [previousWeights]
  constructor
  · intro h i
    have hh := h.2 i
    rw [successiveThresholds, he, max_lt_iff] at hh
    exact hh
  · intro h
    refine ⟨fun i => zero_lt_one.trans (h i).1, fun i => ?_⟩
    rw [successiveThresholds, he, max_lt_iff]
    exact h i

private theorem thresholds_subtuple {m n : ℕ} {D : ℚ} (hD : 0 ≤ D)
    (e : Fin m ↪o Fin n) {w : Fin n → ℚ} (hw : AboveThresholds (successiveThresholds n D) w) :
    AboveThresholds (successiveThresholds m D) (w ∘ e) := by
  rw [threshold_characterization] at hw ⊢
  intro i
  refine ⟨(hw (e i)).1, ?_⟩
  let f : Fin i.val ↪ Fin (e i).val :=
    ⟨fun j => ⟨(e ⟨j,j.isLt.trans i.isLt⟩).val, e.strictMono j.isLt⟩,
      fun a b hab => by
        apply Fin.ext
        have hh := congrArg (fun x : Fin (e i).val => x.val) hab
        exact congrArg (fun x : Fin m => x.val) (e.injective (Fin.ext hh))⟩
  let g (j : Fin (e i).val) := w ⟨j,j.isLt.trans (e i).isLt⟩
  have hle : (∏ j : Fin i.val, w (e ⟨j,j.isLt.trans i.isLt⟩)) ≤
      ∏ j : Fin (e i).val, w ⟨j,j.isLt.trans (e i).isLt⟩ := by
    calc
      _ = ∏ j : Fin i.val, g (f j) := rfl
      _ = ∏ j ∈ Finset.univ.map f, g j := (Finset.prod_map Finset.univ f g).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun j _ => zero_le_one.trans ((hw ⟨j,j.isLt.trans (e i).isLt⟩).1.le))
        (fun j _ _ => (hw ⟨j,j.isLt.trans (e i).isLt⟩).1.le)
  exact (mul_le_mul_of_nonneg_left hle hD).trans_lt (hw (e i)).2

private theorem rate_nonneg (p n : ℕ) :
    0 ≤ valuationWeight p n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

private theorem rate_le_log (p n : ℕ) (hn : 0 < n) :
    valuationWeight p n ≤ Real.log (n : ℝ) := by
  have hdiv := Nat.ordProj_dvd n p
  have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn hdiv
  have hpos : 0 < p ^ n.factorization p := Nat.pos_of_dvd_of_pos hdiv hn
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos : (0 : ℝ) < ((p ^ n.factorization p : ℕ) : ℝ))
    (Nat.cast_le.mpr hle : ((p ^ n.factorization p : ℕ) : ℝ) ≤ n)
  simpa only [Nat.cast_pow, Real.log_pow, valuationWeight] using h

private theorem log_smooth (S : Finset ℕ) (n : ℕ) :
    Real.log (smoothPart S n : ℝ) = ∑ r ∈ S.filter Nat.Prime, valuationWeight r n := by
  simp only [smoothPart, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun r hr => pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hr).2.ne_zero))]
  simp only [valuationWeight, Real.log_pow]

private theorem log_smooth_le (S : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    Real.log (smoothPart S n : ℝ) ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by exact_mod_cast smoothPart_pos S n) (by exact_mod_cast smoothPart_le S hn)

private theorem valuation_dvd {b n : ℕ} (hb : Nat.Prime b) (hn : n ≠ 0)
    (h : 0 < valuationWeight b n) : b ∣ n := by
  apply (hb.dvd_iff_one_le_factorization hn).2
  have hpos := pos_of_mul_pos_left h (Real.log_natCast_nonneg _)
  exact_mod_cast hpos

private theorem rounded_rate {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    (⌊(k : ℝ)*r⌋₊ : ℝ) / k ≤ r ∧ r < (⌊(k : ℝ)*r⌋₊ : ℝ) / k + 1 / k := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · apply (div_le_iff₀ hkp).2
    simpa only [mul_comm] using Nat.floor_le (mul_nonneg hkp.le hr)
  · rw [← add_div, lt_div_iff₀ hkp, mul_comm r]
    exact Nat.lt_floor_add_one _

private theorem numerator_height {ε : ℚ} (he : 0 < ε) (S : Finset ℕ) (p : ℤ) (q : ℕ)
    (hp : p ≠ 0) (hq : 2 ≤ q) (hw : (profileMinWeight ε : ℝ) ≤ Real.log (q : ℝ))
    (herr : |Lemniscate.Omega - (p : ℝ)/q| ≤
      (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ)^(-(2 + (ε : ℝ)))) :
    (p.natAbs : ℝ) ≤ (q : ℝ)^2 ∧ |Lemniscate.Omega - (p : ℝ)/q| ≤ 1 := by
  let η : ℝ := (min ε 1 : ℚ)
  have hη : 0 < η := Rat.cast_pos.mpr (lt_min he (by norm_num))
  have hηe : η ≤ (ε : ℝ) := (Rat.cast_le (K := ℝ)).mpr (min_le_left _ _)
  have hq₁ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlog : 6 / η ≤ Real.log (q : ℝ) := by
    have const := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (6 / min ε 1 : ℚ))
    simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] at const
    dsimp [profileMinWeight] at hw
    push_cast at hw
    linarith only [const, hw, (Nat.cast_nonneg (minWeight (profileStep ε)) : (0 : ℝ) ≤ _)]
  have hlog₄ : 4 ≤ Real.log (q : ℝ) := by
    dsimp [profileMinWeight] at hw
    push_cast at hw
    linarith only [hw, (Nat.cast_nonneg (minWeight (profileStep ε)) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg ⌈6 / min ε 1⌉₊ : (0 : ℝ) ≤ _)]
  have hsmall : (q : ℝ)^(-(ε : ℝ)) ≤ 1/8 := by
    apply (Real.rpow_le_rpow_of_exponent_le hq₁.le (neg_le_neg hηe)).trans
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq₁)]
    have h := (div_le_iff₀ hη).mp hlog
    have hlog8 : Real.log 8 ≤ 6 := by
      rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have harg : Real.log (q : ℝ) * -η ≤ -Real.log 8 := by linarith
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), one_div] using
      (Real.exp_le_exp.mpr harg)
  have happ := herr.trans (twosided_rhs_le S (ε : ℝ) p q hp (by omega))
  have ha := happ.trans (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))
  have habs : |(p : ℝ) / q| ≤ 8 := by
    have h := abs_sub_abs_le_abs_sub ((p : ℝ) / q) Lemniscate.Omega
    rw [abs_of_pos Lemniscate.Omega_pos, abs_sub_comm] at h
    linarith [period_bounds.2]
  have hq8 : (8 : ℝ) ≤ q := by
    apply (Real.log_le_log_iff (by norm_num) (zero_lt_one.trans hq₁)).mp
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hpq : (p.natAbs : ℝ) ≤ 8 * (q : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rw [abs_div, abs_of_pos (zero_lt_one.trans hq₁)] at habs
    exact (div_le_iff₀ (zero_lt_one.trans hq₁)).mp habs
  exact ⟨hpq.trans (by nlinarith [mul_le_mul_of_nonneg_right hq8 (zero_lt_one.trans hq₁).le]),
    ha.trans (by linarith)⟩


private theorem fixed_profile_impossible {ε : ℚ} (he : 0 < ε)
    (Pq Pp : Finset ℕ) (a : ℕ → ℝ) (hdisj : Disjoint Pq Pp)
    (hprime : ∀ b ∈ Pq ∪ Pp, Nat.Prime b) (ha : ∀ b ∈ Pq ∪ Pp, 0 ≤ a b)
    (ν : ℝ) (hν : 0 ≤ ν)
    (heff : 2 + ((min ε 1 : ℚ) : ℝ) ≤ ν + ((∑ b ∈ Pq,a b) + ∑ b ∈ Pp,a b))
    (hcap : ν + ((∑ b ∈ Pq,a b) + ∑ b ∈ Pp,a b) ≤ 3)
    (p : Fin (tupleLength ε) → ℤ) (q : Fin (tupleLength ε) → ℕ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, 2 ≤ q i)
    (hT : AboveThresholds (successiveThresholds (tupleLength ε) (separationParameter he))
      (rationalLogWeights q))
    (hw : ∀ i, (minWeight ε : ℝ) ≤ MatrixArithmetic.logWeights q i)
    (he₀ : ∀ i, |Lemniscate.Omega - (p i : ℝ)/q i| ≤ (q i : ℝ)^(-ν))
    (hden : ∀ b ∈ Pq, ∀ i, a b * Real.log (q i : ℝ) ≤ valuationWeight b (q i))
    (hnum : ∀ b ∈ Pp, ∀ i, a b * Real.log (q i : ℝ) ≤ valuationWeight b (p i).natAbs) : False := by
  let d := scalarData he
  let Uq := ∑ b ∈ Pq, a b
  let Up := ∑ b ∈ Pp, a b
  have hU : 0 ≤ Uq + Up := by
    exact add_nonneg (Finset.sum_nonneg fun b hb => ha b (Finset.mem_union_left _ hb))
      (Finset.sum_nonneg fun b hb => ha b (Finset.mem_union_right _ hb))
  apply no_tuple_of_minor_lower he ν (Uq + Up) hν hU heff hcap p q hp hq hT hw he₀
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    eventually_cheap_label_card d q hq (label_margins he).1,
    eventually_cheap_numerator_label_card d q hq (label_margins he).2] with H hH hqcard hpcard
  intro _J S _ _ selection hdet
  have hX : 0 < (minWeight ε : ℝ) := Nat.cast_pos.mpr (minWeight_pos ε)
  have h := selected_minor_twosided_lower d Pq Pp a hdisj hprime ha p q hq
    hden hnum (minWeight ε) H hX hH hw hqcard hpcard S selection hdet
  simpa only [Uq, Up, add_div, add_assoc] using h

private theorem exp_error_bound (S : Finset ℕ) (p : ℤ) (q : ℕ) (ε a : ℝ)
    (hq : 1 < (q : ℝ)) (ha :
      Real.log (smoothPart S p.natAbs : ℝ) + Real.log (smoothPart S q : ℝ) ≤ a * Real.log (q : ℝ)) :
    (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ)^(-(2+ε)) ≤
      (q : ℝ)^(-(2+ε-a)) := by
  have hp' : 0 < (smoothPart S p.natAbs : ℝ) := by exact_mod_cast smoothPart_pos S p.natAbs
  have hq' : 0 < (smoothPart S q : ℝ) := by exact_mod_cast smoothPart_pos S q
  have hq₀ := zero_lt_one.trans hq
  have h := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hp', Real.exp_log hq', mul_comm a, ← Real.rpow_def_of_pos hq₀] at h
  calc
    _ ≤ (q : ℝ)^a * (q : ℝ)^(-(2+ε)) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hq₀.le _)
    _ = _ := by rw [← Real.rpow_add hq₀]; congr 1; ring

private theorem bin_pigeonhole {m k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (hcard : Fintype.card B = k) (hk : 0 < k) (color : Fin (k*m) → B) :
    ∃ (e : Fin m ↪o Fin (k*m)) (c : B), ∀ i, color (e i) = c := by
  classical
  let fiber (c : B) := Finset.univ.filter (fun i => color i = c)
  have h : ∃ c, m ≤ (fiber c).card := by
    by_contra! h
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hk)
    have hm : 0 < m := Nat.zero_lt_of_lt (h c)
    have hs : k*m = ∑ c : B, (fiber c).card := by
      simpa only [Fintype.card_fin, Finset.card_univ, fiber] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := color) (fun _ _ => Finset.mem_univ _))
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset B))
      (fun d _ => (Nat.le_sub_one_of_lt (h d) : (fiber d).card ≤ m-1))
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← hs] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm Nat.one_pos) hk)) hle
  obtain ⟨c,hc⟩ := h
  let u := Finset.univ.filter (fun i => color i = c)
  let e : Fin m ↪o Fin (k*m) := (Fin.castLEOrderEmb hc).trans (u.orderEmbOfFin rfl)
  exact ⟨e,c,fun i => (Finset.mem_filter.mp (u.orderEmbOfFin_mem rfl (Fin.castLEOrderEmb hc i))).2⟩

end LemniscateDyadic.SiegelLandau

namespace LemniscateDyadic

open MeasureTheory QuadraticPi SeparatedWeightPA PAWeightGeometry
open SiegelLandau LemniscateInterpolationMatrix FinitePrimes

/-- The effective finite-profile version for reduced fractions over any finite set of primes. -/
theorem omega_siegel_landau_twosided_finite_S_explicit (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ¬ ∃ (p : Fin (profileTupleLength S ε) → ℤ) (q : Fin (profileTupleLength S ε) → ℕ),
      Function.Injective (fun i => (p i : ℝ)/(q i : ℝ)) ∧
      AboveThresholds (successiveThresholds (profileTupleLength S ε)
        (separationParameter (profileStep_pos hε))) (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (profileMinWeight ε : ℝ) ≤ Real.log (q i : ℝ) ∧
        p i ≠ 0 ∧ Nat.Coprime (p i).natAbs (q i)) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t^4)) - (p i : ℝ)/(q i : ℝ)| ≤
        ((∏ r ∈ S, r ^ (p i).natAbs.factorization r : ℕ) : ℝ) *
          ((∏ r ∈ S, r ^ (q i).factorization r : ℕ) : ℝ) * (q i : ℝ)^(-(2+(ε : ℝ)))) := by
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
  let height (i : Fin (profileTupleLength S ε)) (s : Bool) :=
    if s then (p i).natAbs else q i
  let rate (i : Fin (profileTupleLength S ε)) (r : ℕ) (s : Bool) :=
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
  let B := (↥S × Bool) → Fin (2*k+1)
  let color (i : Fin (profileTupleLength S ε)) : B := fun j =>
    ⟨⌊(k : ℝ) * rate i j.1 j.2⌋₊, by
      apply Nat.lt_succ_iff.mpr
      apply Nat.floor_le_of_le
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (hrate i j.1 j.2).2 hkR.le]⟩
  have hcard : Fintype.card B = binCount S ε := by
    simp [B, binCount, k, mul_comm]
  have hbins : 0 < binCount S ε := by unfold binCount; positivity
  obtain ⟨e,c,hc⟩ := bin_pigeonhole hcard hbins color
  let P := S.filter Nat.Prime
  let a (s : Bool) (r : ℕ) : ℝ :=
    if hr : r ∈ S then ((c (⟨r,hr⟩,s)).val : ℝ) / k else 0
  have ha0 (s r) : 0 ≤ a s r := by
    unfold a
    split <;> positivity
  have hround (i : Fin m) (s : Bool) (r : ℕ) (hr : r ∈ P) :
      a s r ≤ rate (e i) r s ∧ rate (e i) r s < a s r + 1/(k : ℝ) := by
    have hm := (Finset.mem_filter.mp hr).1
    have h := congrArg (fun x : B => (x (⟨r,hm⟩,s)).val) (hc i)
    change ⌊(k : ℝ) * rate (e i) r s⌋₊ = (c (⟨r,hm⟩,s)).val at h
    simpa only [a, dite_eq_left hm, h] using rounded_rate hk (hrate (e i) r s).1
  let Pq := P.filter (fun r => 0 < a false r)
  let Pp := P.filter (fun r => 0 < a true r)
  let z : Fin m := ⟨0, by unfold m; exact tupleLength_pos ε'⟩
  have hdisj : Disjoint Pq Pp := by
    apply Finset.disjoint_left.mpr
    intro r hq' hp'
    obtain ⟨hP,hq'⟩ := Finset.mem_filter.mp hq'
    have hp' := (Finset.mem_filter.mp hp').2
    have hpr := (Finset.mem_filter.mp hP).2
    have hvq : 0 < valuationWeight r (q (e z)) := (div_pos_iff_of_pos_right (hlog (e z))).mp
      (hq'.trans_le (hround z false r hP).1)
    have hvp : 0 < valuationWeight r (p (e z)).natAbs := (div_pos_iff_of_pos_right (hlog (e z))).mp
      (hp'.trans_le (hround z true r hP).1)
    have hqD := valuation_dvd hpr (show q (e z) ≠ 0 by have := (hheight (e z)).1; omega) hvq
    have hpD := valuation_dvd hpr (by simpa using (hheight (e z)).2.2.1) hvp
    exact hpr.not_dvd_one (by simpa only [(hheight (e z)).2.2.2.gcd_eq_one] using Nat.dvd_gcd hpD hqD)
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

end LemniscateDyadic
