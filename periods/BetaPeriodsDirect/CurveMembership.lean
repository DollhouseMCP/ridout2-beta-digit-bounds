import BetaPeriodsDirect.RegularBeta
import OAI.NumberTheory.Transcendence.AffineSol
import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import OAI.NumberTheory.Transcendence.Curves.Algebra
import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois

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

def coverEq (hm : 0 < m) : EtRoot (line hm).R where
  n := m
  ne := hm.ne'
  t := ↑((line hm).d_unit.unit⁻¹)
  t_unit := ((line hm).d_unit.unit⁻¹).isUnit
  n_unit := by
    have h : IsUnit (m : qbar) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
    simpa using h.map (algebraMap qbar (line hm).R)

abbrev Alg (hm : 0 < m) := (coverEq hm).Alg

def coord (hm : 0 < m) : Alg hm := algebraMap (line hm).R (Alg hm) (line hm).t

def coeff (hm : 0 < m) (a b : ℕ) : Alg hm :=
  (m : Alg hm) * coord hm ^ (a - 1) * (1 - coord hm) ^ (b - 1) *
    (coverEq hm).root ^ (a + b)

theorem smooth (hm : 0 < m) : SmoothCurve qbar (Alg hm) :=
  SmoothCurve.of_etale qbar (line hm).R (Alg hm)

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

theorem base_inv (hm : 0 < m) (s : ℝ) :
    basePt hm s (coverEq hm).t = (den m s : ℂ)⁻¹ := by
  have h : (coverEq hm).t * algebraMap qbar[X] (line hm).R (line hm).d = 1 :=
    (line hm).d_unit.unit.inv_mul
  apply eq_inv_of_mul_eq_one_left
  rw [← base_den hm s, ← map_mul, h, map_one]

def liftPt (hm : 0 < m) (s : ℝ) : Sol (basePt hm s).toRingHom (Alg hm) :=
  (coverEq hm).lift (basePt hm s).toRingHom (zetaR m s : ℂ) (by
    change (zetaR m s : ℂ) ^ m = basePt hm s (coverEq hm).t
    rw [← Complex.ofReal_pow, root_pow_inv hm, Complex.ofReal_inv, base_inv])

def path (hm : 0 < m) (s : ℝ) : Sol (algebraMap qbar ℂ) (Alg hm) :=
  ((liftPt hm s).restrictScalars qbar).ofEq (RingHom.ext (basePt hm s).commutes)

theorem path_eval (hm : 0 < m) (s : ℝ) :
    path hm s (coord hm) = (s : ℂ) ∧
    path hm s (coverEq hm).root = (zetaR m s : ℂ) := by
  constructor
  · change liftPt hm s (algebraMap (line hm).R (Alg hm) (line hm).t) = _
    rw [Sol.commutes, Sol.coe_toRingHom, base_t]
  · change liftPt hm s (coverEq hm).root = _
    exact (coverEq hm).lift_root ..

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

theorem path_mk (hm : 0 < m) (s : ℝ) (p : Polynomial (line hm).R) :
    path hm s (AdjoinRoot.mk (coverEq hm).poly p) =
      p.eval₂ (basePt hm s).toRingHom (zetaR m s : ℂ) := rfl

theorem path_regular (hm : 0 < m) (f : Alg hm) :
    ContDiff ℝ 1 (fun s => path hm s f) ∧
    path hm 0 f ∈ qbar ∧ path hm 1 f ∈ qbar := by
  change Regular (fun s => path hm s f)
  have hz : Regular (fun s => (zetaR m s : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp (root_c1 hm),
      by simp [zetaR, den, hm.ne'], by simp [zetaR, den, hm.ne']⟩
  refine AdjoinRoot.induction_on (coverEq hm).poly
    (C := fun y => Regular (fun s => path hm s y)) f ?_
  intro p
  simp only [path_mk]
  exact regular_poly (fun s => (basePt hm s).toRingHom) _ (base_regular hm) hz p

theorem pull (hm : 0 < m) (a b : ℕ) (s : ℝ) :
    pullCoeff (path hm) [(coeff hm a b, coord hm)] s = (rho m a b s : ℂ) := by
  have ht (u : ℝ) := (path_eval hm u).1
  have hd : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))
  simp only [pullCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, ht, hd.deriv, mul_one]
  simp [coeff, rho, ht, (path_eval hm s).2]

theorem beta_mem_periods (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    (betaR ((a : ℝ) / m) ((b : ℝ) / m) : ℂ) ∈ Curves.periods := by
  let := smooth hm
  have hc : PiecewiseSmooth (path hm) := .of_contDiff fun f => (path_regular hm f).1
  have h := wordIntegral_mem_periods hc (fun f => (path_regular hm f).2.1)
    (fun f => (path_regular hm f).2.2) [[(coeff hm a b, coord hm)]]
  rw [beta_eq_regular hm ha hb, ← intervalIntegral.integral_ofReal]
  simpa only [wordIntegral, pull, mul_one] using h

theorem beta_rational_mem_periodField (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    (betaR ((a : ℝ) / m) ((b : ℝ) / m) : ℂ) ∈ Curves.periodField :=
  Curves.periods_subset (beta_mem_periods hm ha hb)

theorem scaled_rat {r : ℚ} (hr : 0 < r) {d : ℕ} (hd : 0 < d) :
    (((r.num.natAbs * d : ℕ) : ℝ) / ((r.den * d : ℕ) : ℝ)) = (r : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne'),
    Rat.cast_def, ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le]

theorem betaQ_mem_periodField {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    Complex.betaIntegral (r : ℂ) (s : ℂ) ∈ Curves.periodField := by
  have ha := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne') s.den_pos
  have hb := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hs).ne') r.den_pos
  have h := beta_rational_mem_periodField (Nat.mul_pos r.den_pos s.den_pos) ha hb
  rw [scaled_rat hr s.den_pos, Nat.mul_comm r.den s.den, scaled_rat hs r.den_pos,
    beta_cast (Rat.cast_pos.mpr hr) (Rat.cast_pos.mpr hs)] at h
  simpa using h

theorem beta_fifth_mem_periodField : (fifth : ℂ) ∈ Curves.periodField := by
  simpa [fifth] using beta_rational_mem_periodField (m := 5) (a := 1) (b := 1)
    (by decide) (by decide) (by decide)

theorem beta_seventh_mem_periodField :
    (betaR (1 / 7) (1 / 7) : ℂ) ∈ Curves.periodField := by
  simpa using beta_rational_mem_periodField (m := 7) (a := 1) (b := 1)
    (by decide) (by decide) (by decide)

theorem omega_mem_periodField : (Omega : ℂ) ∈ Curves.periodField := by
  have h := beta_rational_mem_periodField (m := 4) (a := 1) (b := 2)
    (by decide) (by decide) (by decide)
  have he : Omega = betaR (1 / 4) (1 / 2) / 2 := by rw [beta_quarter_eq]; ring
  rw [he, Complex.ofReal_div]
  refine div_mem ?_ (by norm_num)
  norm_num at h ⊢
  exact h

theorem pi_div_omega_mem_periodField : (ratio : ℂ) ∈ Curves.periodField := by
  rw [ratio, Complex.ofReal_div]
  exact div_mem Curves.pi_mem_periodField omega_mem_periodField

end BetaPeriodsDirect
