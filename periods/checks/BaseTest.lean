import BetaPeriodsDirect.RegularBeta
import OAI.NumberTheory.Transcendence.AffineSol
import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import OAI.NumberTheory.Transcendence.Curves.PeriodDefs

/-! One letter on the étale chart Z^m = 1 / (S^m + (1-S)^m). -/

noncomputable section
open OAI.NumberTheory.Transcendence
open Curves Polynomial
namespace BetaPeriodsDirect

variable {m a b : ℕ}

def line (hm : 0 < m) : Curves.Line qbar :=
  ⟨X ^ m + (1 - X) ^ m, by
    intro h
    have e := congrArg (Polynomial.eval (0 : qbar)) h
    simp [hm.ne'] at e⟩

theorem eval_den (hm : 0 < m) (s : ℝ) :
    (line hm).d.eval₂ (algebraMap qbar ℂ) (s : ℂ) = (den m s : ℂ) := by
  simp [line, den]

theorem den_ne (hm : 0 < m) (s : ℝ) : (den m s : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (den_pos hm s).ne'

def basePt (hm : 0 < m) (s : ℝ) : Sol (algebraMap qbar ℂ) (line hm).R :=
  (line hm).eval (algebraMap qbar ℂ) (s : ℂ) (by
    rw [eval_den]
    exact (den_ne hm s).isUnit)

theorem base_t (hm : 0 < m) (s : ℝ) : basePt hm s (line hm).t = (s : ℂ) :=
  (line hm).eval_t ..

theorem base_den (hm : 0 < m) (s : ℝ) :
    basePt hm s (algebraMap qbar[X] (line hm).R (line hm).d) = (den m s : ℂ) := by
  rw [(line hm).sol_poly, base_t, eval_den]

/-- Keep the endpoint conditions alongside differentiability throughout both
polynomial inductions. -/
def Regular (f : ℝ → ℂ) : Prop := ContDiff ℝ 1 f ∧ f 0 ∈ qbar ∧ f 1 ∈ qbar

theorem Regular.add {f g : ℝ → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun s => f s + g s) :=
  ⟨hf.1.add hg.1, add_mem hf.2.1 hg.2.1, add_mem hf.2.2 hg.2.2⟩

theorem Regular.mul {f g : ℝ → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun s => f s * g s) :=
  ⟨hf.1.mul hg.1, mul_mem hf.2.1 hg.2.1, mul_mem hf.2.2 hg.2.2⟩

theorem Regular.pow {f : ℝ → ℂ} (hf : Regular f) (n : ℕ) :
    Regular (fun s => f s ^ n) :=
  ⟨hf.1.pow n, pow_mem hf.2.1 n, pow_mem hf.2.2 n⟩

theorem regular_poly {R : Type} [CommRing R] (e : ℝ → R →+* ℂ) (z : ℝ → ℂ)
    (he : ∀ r, Regular (fun s => e s r)) (hz : Regular z) (p : R[X]) :
    Regular (fun s => p.eval₂ (e s) (z s)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih jh =>
    simp only [eval₂_add]
    exact ih.add jh
  | monomial n r =>
    simp only [eval₂_monomial]
    exact (he r).mul (hz.pow n)

theorem base_regular (hm : 0 < m) (f : (line hm).R) :
    Regular (fun s => basePt hm s f) := by
  obtain ⟨n,p,h⟩ := IsLocalization.Away.surj (line hm).d f
  have hf (s : ℝ) : basePt hm s f =
      p.eval₂ (algebraMap qbar ℂ) (s : ℂ) * ((den m s : ℂ)⁻¹) ^ n := by
    have hp := (line hm).sol_poly (basePt hm s) p
    rw [base_t, ← h, map_mul, map_pow, base_den] at hp
    rw [← hp, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (den_ne hm s)), mul_one]
  have hx : Regular (fun s => (s : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff, by simp, by simp⟩
  have hd : ContDiff ℝ 1 (den m) := by unfold den; fun_prop
  have hi : Regular (fun s => (den m s : ℂ)⁻¹) :=
    ⟨(Complex.ofRealCLM.contDiff.comp hd).inv (den_ne hm),
      by simp [den, hm.ne'], by simp [den, hm.ne']⟩
  simp only [hf]
  exact (regular_poly (fun _ => algebraMap qbar ℂ) _ (fun r =>
    ⟨contDiff_const, r.property, r.property⟩) hx p).mul (hi.pow n)

theorem scaled_rat {r : ℚ} (hr : 0 < r) {d : ℕ} (hd : 0 < d) :
    (((r.num.natAbs * d : ℕ) : ℝ) / ((r.den * d : ℕ) : ℝ)) = (r : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne'),
    Rat.cast_def, ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le]


theorem common_denominators {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (hmem : ∀ {m a b : ℕ}, 0 < m → 0 < a → 0 < b →
      (betaR ((a : ℝ) / m) ((b : ℝ) / m) : ℂ) ∈ Curves.periodField) :
    Complex.betaIntegral (r : ℂ) (s : ℂ) ∈ Curves.periodField := by
  have ha := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne') s.den_pos
  have hb := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hs).ne') r.den_pos
  have h := hmem (Nat.mul_pos r.den_pos s.den_pos) ha hb
  rw [scaled_rat hr s.den_pos, Nat.mul_comm r.den s.den, scaled_rat hs r.den_pos,
    beta_cast (Rat.cast_pos.mpr hr) (Rat.cast_pos.mpr hs)] at h
  simpa using h

theorem half_quarter (hmem : ∀ {m a b : ℕ}, 0 < m → 0 < a → 0 < b →
      (betaR ((a : ℝ) / m) ((b : ℝ) / m) : ℂ) ∈ Curves.periodField) :
    (Omega : ℂ) ∈ Curves.periodField := by
  have h := hmem (m := 4) (a := 1) (b := 2)
    (by decide) (by decide) (by decide)
  have he : Omega = betaR (1 / 4) (1 / 2) / 2 := by rw [beta_quarter_eq]; ring
  rw [he, Complex.ofReal_div]
  refine div_mem ?_ (by norm_num)
  norm_num at h ⊢
  exact h

end BetaPeriodsDirect
