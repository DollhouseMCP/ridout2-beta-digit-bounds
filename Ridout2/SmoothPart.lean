-- Arithmetic conventions adapted from CM Periods Ridout (Apache-2.0, see NOTICE).
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # Smooth part and finite places

The factorization of zero has empty support. Thus the arithmetic product at
zero is one, while the reciprocal identity for norms needs a nonzero input.
-/

namespace Ridout2

/-- Full prime powers of n at the primes in S. -/
def smoothPart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ S.filter Nat.Prime, p ^ n.factorization p

def cofactor (S : Finset ℕ) (n : ℕ) : ℕ := n / smoothPart S n

theorem smoothPart_pos (S : Finset ℕ) (n : ℕ) : 0 < smoothPart S n :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

theorem smoothPart_eq_prod (S : Finset ℕ) (n : ℕ) :
    smoothPart S n = ∏ p ∈ S, p ^ n.factorization p := by
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro p hp h
  have hnp : ¬ p.Prime := fun h' => h (Finset.mem_filter.mpr ⟨hp, h'⟩)
  simp [Nat.factorization_eq_zero_of_not_prime n hnp]

theorem smoothPart_eq_filtered (S : Finset ℕ) (n : ℕ) :
    smoothPart S n = (n.factorization.filter (· ∈ S)).prod (· ^ ·) := by
  rw [smoothPart_eq_prod, Finsupp.prod_of_support_subset _ (s := S)]
  · exact Finset.prod_congr rfl fun p hp => by rw [Finsupp.filter_apply_pos _ _ hp]
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · exact fun p _ => pow_zero p

theorem filter_le_factorization (S : Finset ℕ) (n : ℕ) :
    n.factorization.filter (· ∈ S) ≤ n.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp

theorem factorization_smoothPart (S : Finset ℕ) (n : ℕ) :
    (smoothPart S n).factorization = n.factorization.filter (· ∈ S) := by
  rw [smoothPart_eq_filtered]
  exact Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le_factorization S n)

theorem smoothPart_dvd (S : Finset ℕ) (n : ℕ) : smoothPart S n ∣ n := by
  rw [smoothPart_eq_filtered]
  exact Nat.prod_pow_dvd_of_le_factorization (filter_le_factorization S n)

theorem smoothPart_le (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    smoothPart S n ≤ n := Nat.le_of_dvd hn (smoothPart_dvd S n)

theorem smoothPart_mono {S T : Finset ℕ} (h : S ⊆ T) (n : ℕ) :
    smoothPart S n ≤ smoothPart T n := by
  apply Nat.le_of_dvd (smoothPart_pos _ _)
  rw [smoothPart_eq_prod, smoothPart_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ h

theorem smoothPart_mul (S : Finset ℕ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    smoothPart S (n * m) = smoothPart S n * smoothPart S m := by
  simp only [smoothPart, Nat.factorization_mul hn hm, Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib]

theorem primeFactors_smoothPart (S : Finset ℕ) (n : ℕ) :
    (smoothPart S n).primeFactors = n.primeFactors ∩ S := by
  rw [← Nat.support_factorization, factorization_smoothPart, Finsupp.support_filter,
    Nat.support_factorization, Finset.filter_mem_eq_inter]

theorem smoothPart_eq_one_of_disjoint {S : Finset ℕ} {n : ℕ}
    (h : Disjoint n.primeFactors S) : smoothPart S n = 1 := by
  have he : (smoothPart S n).primeFactors = ∅ := by
    rw [primeFactors_smoothPart, Finset.disjoint_iff_inter_eq_empty.mp h]
  exact (Nat.primeFactors_eq_empty.mp he).resolve_left (smoothPart_pos _ _).ne'

/-- The denominator gain from the shift vanishes for the minimal support. -/
theorem smoothPart_base_gap {b s : ℕ} (hb : 0 < b) (hs : s ≠ 0) :
    smoothPart b.primeFactors (b ^ s - 1) = 1 := by
  have h : Nat.Coprime (b ^ s - 1) (b ^ s) :=
    (Nat.coprime_self_sub_left (Nat.one_le_pow s b hb)).mpr (Nat.coprime_one_left _)
  exact smoothPart_eq_one_of_disjoint (by
    simpa only [Nat.primeFactors_pow b hs] using h.disjoint_primeFactors)

theorem smoothPart_eq_self_iff {S : Finset ℕ} {n : ℕ} (hn : 0 < n) :
    smoothPart S n = n ↔ n.primeFactors ⊆ S := by
  constructor
  · intro h
    have he := primeFactors_smoothPart S n
    rw [h] at he
    exact he.symm ▸ Finset.inter_subset_right
  · intro h
    rw [smoothPart_eq_prod]
    exact (n.factorization.prod_of_support_subset h (· ^ ·) (fun p _ => pow_zero p)).symm.trans
      (Nat.prod_factorization_pow_eq_self hn.ne')

theorem smoothPart_eq_self_of_primeFactors_subset {S : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (hs : n.primeFactors ⊆ S) : smoothPart S n = n :=
  (smoothPart_eq_self_iff hn).mpr hs

theorem smoothPart_pow {S : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (hs : b.primeFactors ⊆ S) (i : ℕ) : smoothPart S (b ^ i) = b ^ i := by
  apply smoothPart_eq_self_of_primeFactors_subset (pow_pos hb i)
  by_cases hi : i = 0
  · simp [hi]
  · rwa [Nat.primeFactors_pow b hi]

theorem cofactor_mul_smoothPart (S : Finset ℕ) (n : ℕ) :
    cofactor S n * smoothPart S n = n := Nat.div_mul_cancel (smoothPart_dvd S n)

theorem cofactor_pos (S : Finset ℕ) {n : ℕ} (hn : 0 < n) : 0 < cofactor S n :=
  Nat.div_pos (smoothPart_le S hn) (smoothPart_pos _ _)

theorem primeFactors_cofactor (S : Finset ℕ) (n : ℕ) :
    (cofactor S n).primeFactors = n.primeFactors \ S := by
  rw [← Nat.support_factorization, cofactor, Nat.factorization_div (smoothPart_dvd _ _),
    factorization_smoothPart, ← Nat.support_factorization n]
  ext p
  simp only [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.tsub_apply,
    Finsupp.filter_apply]
  by_cases h : p ∈ S <;> simp [h]

/-- Typed finite places, with no primality obligation for the caller. -/
def places (S : Finset ℕ) : Finset Nat.Primes := S.subtype Nat.Prime

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

theorem padic_int_le (p : Nat.Primes) {z : ℤ} (hz : z ≠ 0) :
    ‖(z : ℚ_[p.val])‖ ≤ ((p.val : ℝ) ^ z.natAbs.factorization p.val)⁻¹ := by
  rw [← zpow_natCast, ← zpow_neg, Padic.norm_int_le_pow_iff_dvd]
  apply Int.dvd_natAbs.mp
  exact_mod_cast (p.property.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr hz).ne').mpr
    (le_refl (z.natAbs.factorization p.val))

theorem padic_int_eq (p : Nat.Primes) {z : ℤ} (hz : z ≠ 0) :
    ‖(z : ℚ_[p.val])‖ = ((p.val : ℝ) ^ z.natAbs.factorization p.val)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hz : (z : ℚ_[p.val]) ≠ 0),
    Padic.valuation_intCast, Nat.factorization_def _ p.property, zpow_neg, zpow_natCast]
  rfl

theorem prod_inv_prime_powers (S : Finset ℕ) (n : ℕ) :
    ∏ p ∈ places S, ((p.val : ℝ) ^ n.factorization p.val)⁻¹ = (smoothPart S n : ℝ)⁻¹ := by
  rw [Finset.prod_inv_distrib, smoothPart, Nat.cast_prod]
  simp only [Nat.cast_pow]
  exact congrArg Inv.inv (Finset.prod_subtype_eq_prod_filter (s := S) (p := Nat.Prime)
    (fun p : ℕ => (p : ℝ) ^ n.factorization p))

theorem prod_padic_int_le (S : Finset ℕ) {z : ℤ} (hz : z ≠ 0) :
    ∏ p ∈ places S, ‖(z : ℚ_[p.val])‖ ≤ (smoothPart S z.natAbs : ℝ)⁻¹ := by
  rw [← prod_inv_prime_powers]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => padic_int_le p hz)

theorem prod_padic_int (S : Finset ℕ) {z : ℤ} (hz : z ≠ 0) :
    ∏ p ∈ places S, ‖(z : ℚ_[p.val])‖ = (smoothPart S z.natAbs : ℝ)⁻¹ := by
  simp_rw [padic_int_eq _ hz]
  exact prod_inv_prime_powers S _

theorem prod_padic_nat (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ places S, ‖(n : ℚ_[p.val])‖ = (smoothPart S n : ℝ)⁻¹ := by
  simpa only [Int.cast_natCast, Int.natAbs_natCast] using
    prod_padic_int S (by exact_mod_cast hn : (n : ℤ) ≠ 0)

end Ridout2
