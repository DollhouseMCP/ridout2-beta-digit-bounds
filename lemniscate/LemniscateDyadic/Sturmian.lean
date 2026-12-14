import LemniscateDyadic.Reciprocal

namespace LemniscateDyadic

open GenContFract MeasureTheory QuadraticPi

/-- The lower (when `upper = false`) or upper (when `upper = true`) mechanical word.
For an irrational slope in `(0, 1)` and distinct symbols this is a Sturmian word. -/
noncomputable def mechanicalDigit (upper : Bool) (α ρ : ℝ) (d₀ d₁ : ℤ) (n : ℕ) : ℤ :=
  let t := fun j : ℕ => (j : ℝ) * α + ρ
  let rnd := fun z : ℝ => if upper then ⌈z⌉ else ⌊z⌋
  if rnd (t (n + 1)) = rnd (t n) then d₀ else d₁

private theorem cf_signed_error {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      (GenContFract.of α).dens k * α - (GenContFract.of α).nums k = (-1 : ℝ) ^ k * r := by
  let g := GenContFract.of α
  have hn := Internal.cf_not_terminated hα k
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨next, hnext, _⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hgp
  obtain ⟨cur, hcur, hfr, _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hnext
  have hfr0 := (IntFractPair.nth_stream_fr_nonneg hcur).lt_of_ne' hfr
  have hden : 0 < g.dens k := by
    rw [← Internal.cf_den_eq hα k]
    exact_mod_cast (α.convergent k).pos
  have hpB : 0 ≤ (g.contsAux k).b := GenContFract.zero_le_of_contsAux_b
  let z := cur.fr⁻¹ * g.dens k + (g.contsAux k).b
  have hz : 0 < z := add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr hfr0) hden) hpB
  have he := GenContFract.sub_convs_eq hcur
  dsimp only at he
  rw [ite_eq_right hfr, ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b,
    GenContFract.conv_eq_num_div_den] at he
  change α - g.nums k / g.dens k = (-1 : ℝ) ^ k / (g.dens k * z) at he
  refine ⟨z⁻¹, inv_pos.mpr hz, ?_⟩
  calc
    g.dens k * α - g.nums k = g.dens k * (α - g.nums k / g.dens k) := by field_simp
    _ = _ := by rw [he]; field_simp

private theorem cf_best_gap {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ p : ℤ, ∀ (d : ℕ) (m : ℤ), 0 < d → d < (α.convergent (k + 1)).den →
      |((α.convergent k).den : ℝ) * α - (p : ℝ)| ≤ |(d : ℝ) * α - (m : ℝ)| := by
  let g := GenContFract.of α
  obtain ⟨p, q, hp, hq⟩ := Internal.cf_integral_conts α k
  obtain ⟨p', q', hp', hq'⟩ := Internal.cf_integral_conts α (k + 1)
  have hqeq : ((α.convergent k).den : ℝ) = q := (Internal.cf_den_eq hα k).trans hq
  have hq'eq : ((α.convergent (k + 1)).den : ℝ) = q' :=
    (Internal.cf_den_eq hα (k + 1)).trans hq'
  have hq0 : 0 < (q : ℝ) := hqeq ▸ (by exact_mod_cast (α.convergent k).pos)
  have hq'0 : 0 < (q' : ℝ) := hq'eq ▸ (by exact_mod_cast (α.convergent (k + 1)).pos)
  obtain ⟨r, hr, he⟩ := cf_signed_error hα k
  obtain ⟨r', hr', he'⟩ := cf_signed_error hα (k + 1)
  rw [hp, hq] at he
  rw [hp', hq', pow_succ] at he'
  let σ : ℝ := (-1) ^ k
  have hσ : |σ| = 1 := abs_neg_one_pow k
  have hdet := (SimpContFract.of α).determinant (Internal.cf_not_terminated hα k)
  change g.nums k * g.dens (k + 1) - g.dens k * g.nums (k + 1) = _ at hdet
  rw [hp, hq, hp', hq', pow_succ] at hdet
  change (p : ℝ) * q' - (q : ℝ) * p' = σ * (-1) at hdet
  refine ⟨p, fun d m hd hd' => ?_⟩
  let D : ℤ := p * q' - q * p'
  have hDC : (D : ℝ) = (p : ℝ) * q' - (q : ℝ) * p' := by
    simp only [D, Int.cast_sub, Int.cast_mul]
  have hD : (D : ℝ) = -σ := by rw [hDC, hdet]; ring
  have hDsq : (D : ℝ) * (D : ℝ) = 1 := by
    rw [hD, neg_mul_neg, ← pow_two, ← sq_abs, hσ, one_pow]
  let u : ℤ := (m * q' - (d : ℤ) * p') * D
  let v : ℤ := (p * (d : ℤ) - q * m) * D
  have hud : (u : ℝ) * q + (v : ℝ) * q' = (d : ℝ) := by
    push_cast [u, v]
    calc
      _ = (d : ℝ) * ((p : ℝ) * q' - (q : ℝ) * p') * (D : ℝ) := by ring
      _ = _ := by rw [← hDC, mul_assoc, hDsq, mul_one]
  have hup : (u : ℝ) * p + (v : ℝ) * p' = (m : ℝ) := by
    push_cast [u, v]
    calc
      _ = (m : ℝ) * ((p : ℝ) * q' - (q : ℝ) * p') * (D : ℝ) := by ring
      _ = _ := by rw [← hDC, mul_assoc, hDsq, mul_one]
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdq : (d : ℝ) < q' := hq'eq ▸ (by exact_mod_cast hd')
  have herror : (d : ℝ) * α - m = σ * ((u : ℝ) * r - (v : ℝ) * r') := by
    change _ = σ * _ at he
    change _ = σ * (-1) * _ at he'
    calc
      _ = (u : ℝ) * ((q : ℝ) * α - p) + (v : ℝ) * ((q' : ℝ) * α - p') := by
        rw [← hud, ← hup]
        ring
      _ = _ := by rw [he, he']; ring
  rw [hqeq, he, herror, abs_mul, abs_mul, hσ, one_mul, one_mul, abs_of_pos hr]
  by_cases hu : 0 < u
  · have hu1 : 1 ≤ (u : ℝ) := by exact_mod_cast hu
    have hv : (v : ℝ) ≤ 0 := by
      by_contra! hv
      have hv1 : 1 ≤ (v : ℝ) := by
        have hv' : 0 < v := Int.cast_pos.mp hv
        exact_mod_cast (show 1 ≤ v by omega)
      nlinarith only [hud, hdq, mul_nonneg (zero_le_one.trans hu1) hq0.le,
        mul_le_mul_of_nonneg_right hv1 hq'0.le]
    apply le_trans _ (le_abs_self _)
    nlinarith only [mul_le_mul_of_nonneg_right hu1 hr.le, mul_nonpos_of_nonpos_of_nonneg hv hr'.le]
  · have hu0 : (u : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hu)
    have hv : 0 < (v : ℝ) := by
      by_contra! hv
      linarith only [hud, hd0, mul_nonpos_of_nonpos_of_nonneg hu0 hq0.le,
        mul_nonpos_of_nonpos_of_nonneg hv hq'0.le]
    have hv1 : 1 ≤ (v : ℝ) := by
      have hv' : 0 < v := Int.cast_pos.mp hv
      exact_mod_cast (show 1 ≤ v by omega)
    have hu' : (u : ℝ) < 0 := by
      by_contra! hu'
      linarith only [hud, hdq, mul_nonneg hu' hq0.le, mul_le_mul_of_nonneg_right hv1 hq'0.le]
    have hu1 : (u : ℝ) ≤ -1 := by
      have huI : u < 0 := Int.cast_lt_zero.mp hu'
      exact_mod_cast (show u ≤ -1 by omega)
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_le_mul_of_nonneg_right hu1 hr.le, mul_nonneg hv.le hr'.le]

private theorem cf_large_ratio {α : ℝ} (hα : Irrational α) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 3 * (α.convergent k).den ≤ 2 * (α.convergent (k + 1)).den := by
  let q := fun j => (α.convergent j).den
  by_cases h : 3 * q K ≤ 2 * q (K + 1)
  · exact ⟨K, le_rfl, h⟩
  · refine ⟨K + 1, K.le_succ, ?_⟩
    change 3 * q (K + 1) ≤ 2 * q (K + 2)
    have hn := Internal.cf_not_terminated hα (K + 1)
    obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hn
    have ha := (GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
    have hb := GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hgp)
    have hr := GenContFract.dens_recurrence hgp rfl rfl
    rw [ha, one_mul, ← Internal.cf_den_eq hα K, ← Internal.cf_den_eq hα (K + 1),
      ← Internal.cf_den_eq hα (K + 2)] at hr
    have hgrow : q (K + 1) + q K ≤ q (K + 2) := by
      exact_mod_cast (show (q (K + 1) : ℝ) + q K ≤ (q (K + 2) : ℝ) by
        rw [hr]
        apply add_le_add _ le_rfl
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hb
          (show 0 ≤ (q (K + 1) : ℝ) from Nat.cast_nonneg _))
    omega

-- Two visits to the exceptional interval are separated by the next denominator.
private theorem floor_block {β τ : ℝ} {p : ℤ} {s Q : ℕ}
    (hgap : ∀ (d : ℕ) (m : ℤ), 0 < d → d < Q →
      |(s : ℝ) * β - (p : ℝ)| ≤ |(d : ℝ) * β - (m : ℝ)|) :
    ∃ i : ℕ, i ≤ Q ∧ ∀ j < Q - 1,
      ⌊((i + j + s : ℕ) : ℝ) * β + τ⌋ = ⌊((i + j : ℕ) : ℝ) * β + τ⌋ + p := by
  let t := fun j : ℕ => (j : ℝ) * β + τ
  let δ := (s : ℝ) * β - (p : ℝ)
  let bad := fun j => ⌊t j + δ⌋ ≠ ⌊t j⌋
  have hp' (j : ℕ) : t (j + s) = (t j + δ) + (p : ℝ) := by
    dsimp [t, δ]
    push_cast
    ring
  have hvisit (j : ℕ) (hj : bad j) : Int.fract (t j) + δ < 0 ∨ 1 ≤ Int.fract (t j) + δ := by
    by_contra! h
    apply hj
    exact Int.floor_eq_iff.mpr (by
      simp only [Int.fract] at h
      constructor <;> linarith only [h.1, h.2])
  have hsep (j l : ℕ) (hj : bad j) (hl : bad l) (hjl : j < l) (hshort : l - j < Q) : False := by
    have hj0 := Int.fract_nonneg (t j)
    have hj1 := Int.fract_lt_one (t j)
    have hl0 := Int.fract_nonneg (t l)
    have hl1 := Int.fract_lt_one (t l)
    have hdiff : |Int.fract (t l) - Int.fract (t j)| < |δ| := by
      rcases le_or_gt 0 δ with hd | hd
      · rw [abs_of_nonneg hd, abs_lt]
        rcases hvisit j hj with h | h <;> rcases hvisit l hl with h' | h' <;>
          constructor <;> linarith only [h, h', hd, hj0, hj1, hl0, hl1]
      · rw [abs_of_neg hd, abs_lt]
        rcases hvisit j hj with h | h <;> rcases hvisit l hl with h' | h' <;>
          constructor <;> linarith only [h, h', hd, hj0, hj1, hl0, hl1]
    have he : Int.fract (t l) - Int.fract (t j) =
        ((l - j : ℕ) : ℝ) * β - ((⌊t l⌋ - ⌊t j⌋ : ℤ) : ℝ) := by
      simp only [Int.fract, t, Nat.cast_sub hjl.le, Int.cast_sub]
      ring
    rw [he] at hdiff
    exact (not_lt_of_ge (hgap (l - j) (⌊t l⌋ - ⌊t j⌋) (by omega) hshort)) hdiff
  have hgood (j : ℕ) (hj : ¬bad j) : ⌊t (j + s)⌋ = ⌊t j⌋ + p := by
    rw [hp', Int.floor_add_intCast, not_ne_iff.mp hj]
  by_cases h : ∃ j < Q, bad j
  · obtain ⟨j, hj, hbad⟩ := h
    refine ⟨j + 1, by omega, fun l hl => hgood (j + 1 + l) (fun hb => ?_)⟩
    exact hsep j (j + 1 + l) hbad hb (by omega) (by omega)
  · push Not at h
    exact ⟨0, Nat.zero_le _, fun j hj => hgood (0 + j) (h (0 + j) (by omega))⟩

/-- Equal-block separation obstructs a mechanical tail for either rounding convention. -/
theorem not_eventually_sturmian_of_equal_block_separation (w : ℕ → ℤ)
    (hsep : ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, w (i + j) = w (i + s + j)) →
      (L : ℝ) < s + (1 / 7 : ℝ) * ((i + s : ℕ) : ℝ))
    (α ρ : ℝ) (hα : Irrational α) (_hα0 : 0 < α) (_hα1 : α < 1)
    (d₀ d₁ : ℤ) (_hd : d₀ ≠ d₁) (N₀ : ℕ) (upper : Bool) :
    ¬ ∀ n : ℕ, w (N₀ + n) = mechanicalDigit upper α ρ d₀ d₁ n := by
  intro htail
  obtain ⟨N, hN⟩ := hsep
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Internal.convergent_den_tendsto hα).eventually_ge_atTop (N + 2 * N₀ + 30))
  obtain ⟨k, hk, hratio⟩ := cf_large_ratio hα K
  let s := (α.convergent k).den
  let Q := (α.convergent (k + 1)).den
  have hs : N + 2 * N₀ + 30 ≤ s := hK k hk
  obtain ⟨p, hgap⟩ := cf_best_gap hα k
  let β := if upper then -α else α
  let τ := if upper then -ρ else ρ
  let P := if upper then -p else p
  have hgap' (d : ℕ) (m : ℤ) (hd : 0 < d) (hdQ : d < Q) :
      |(s : ℝ) * β - (P : ℝ)| ≤ |(d : ℝ) * β - (m : ℝ)| := by
    cases upper
    · exact hgap d m hd hdQ
    · change |(s : ℝ) * -α - ((-p : ℤ) : ℝ)| ≤ |(d : ℝ) * -α - (m : ℝ)|
      rw [Int.cast_neg, show (s : ℝ) * -α - -(p : ℝ) = -((s : ℝ) * α - p) by ring,
        show (d : ℝ) * -α - (m : ℝ) = -((d : ℝ) * α - ((-m : ℤ) : ℝ)) by push_cast; ring,
        abs_neg, abs_neg]
      exact hgap d (-m) hd hdQ
  obtain ⟨i, hi, hblock⟩ := floor_block (τ := τ) hgap'
  have hword (j : ℕ) : mechanicalDigit upper α ρ d₀ d₁ j =
      (if ⌊((j + 1 : ℕ) : ℝ) * β + τ⌋ = ⌊(j : ℝ) * β + τ⌋ then d₀ else d₁) := by
    cases upper
    · rfl
    · have hround (a : ℝ) : ⌊a * -α + -ρ⌋ = -⌈a * α + ρ⌉ := by
        rw [mul_neg, ← neg_add, Int.floor_neg]
      change (if ⌈((j + 1 : ℕ) : ℝ) * α + ρ⌉ = ⌈(j : ℝ) * α + ρ⌉ then d₀ else d₁) =
        (if ⌊((j + 1 : ℕ) : ℝ) * -α + -ρ⌋ = ⌊(j : ℝ) * -α + -ρ⌋ then d₀ else d₁)
      simp only [hround, neg_inj]
  have heq (j : ℕ) (hj : j < Q - 2) :
      w (N₀ + i + j) = w (N₀ + i + s + j) := by
    rw [show N₀ + i + j = N₀ + (i + j) by omega,
      show N₀ + i + s + j = N₀ + (i + j + s) by omega, htail, htail, hword, hword]
    have h₀ := hblock j (by omega)
    have h₁ := hblock (j + 1) (by omega)
    rw [show i + (j + 1) + s = i + j + s + 1 by omega,
      show i + (j + 1) = i + j + 1 by omega] at h₁
    simp only [h₀, h₁, add_left_inj]
  have hb := hN (N₀ + i) s (Q - 2) (by omega) (by omega) heq
  have hh : N₀ + i + s ≤ 6 * (Q - 2 - s) := by
    change 3 * s ≤ 2 * Q at hratio
    omega
  have hsQ : s ≤ Q - 2 := by
    change 3 * s ≤ 2 * Q at hratio
    omega
  have hhR : ((N₀ + i + s : ℕ) : ℝ) ≤ (6 : ℝ) * (((Q - 2 : ℕ) : ℝ) - s) := by
    rw [← Nat.cast_sub hsQ]
    exact_mod_cast hh
  have hhpos : 0 ≤ ((N₀ + i + s : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith only [hb, hhR, hhpos]

theorem omega_not_eventually_sturmian (b : ℕ) (hb : 2 ≤ b)
    (α ρ : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (d₀ d₁ : ℤ) (hd : d₀ ≠ d₁) (N₀ : ℕ) (upper : Bool) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ¬ ∀ n : ℕ, ⌊(b : ℝ) ^ (N₀ + n + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ (N₀ + n) * x⌋ =
      mechanicalDigit upper α ρ d₀ d₁ n :=
  not_eventually_sturmian_of_equal_block_separation
    (fun j => ⌊(b : ℝ) ^ (j + 1) * Lemniscate.Omega⌋ - (b : ℤ) * ⌊(b : ℝ) ^ j * Lemniscate.Omega⌋)
    (omega_equal_block_separation b hb (1 / 7) (by norm_num)) α ρ hα hα0 hα1 d₀ d₁ hd N₀ upper

theorem omega_inv_not_eventually_sturmian (b : ℕ) (hb : 2 ≤ b)
    (α ρ : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (d₀ d₁ : ℤ) (hd : d₀ ≠ d₁) (N₀ : ℕ) (upper : Bool) :
    let x := (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹
    ¬ ∀ n : ℕ, ⌊(b : ℝ) ^ (N₀ + n + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ (N₀ + n) * x⌋ =
      mechanicalDigit upper α ρ d₀ d₁ n :=
  not_eventually_sturmian_of_equal_block_separation
    (fun j => ⌊(b : ℝ) ^ (j + 1) * Lemniscate.Omega⁻¹⌋ - (b : ℤ) * ⌊(b : ℝ) ^ j * Lemniscate.Omega⁻¹⌋)
    (omega_inv_equal_block_separation b hb (1 / 7) (by norm_num))
    α ρ hα hα0 hα1 d₀ d₁ hd N₀ upper

end LemniscateDyadic
