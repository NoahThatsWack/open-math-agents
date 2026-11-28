import OMAStatements.S_oeis_a260489
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Let C(n) count positive terms of A260488 up to n. Its even members
come from halving, and its odd members are 1 modulo 6. This gives two
recurrences for C. Along the powers of two, 3C(n)-n increases at each
doubling. The nonnegativity assertion was already explained by Peter Munn
in the OEIS entry. -/

open OMA.S_oeis_a260489
open Classical in
private noncomputable def count (n : ℕ) : ℕ := Nat.count positiveTerm (n+1)

private theorem not_zero : ¬positiveTerm 0 := by
  rintro ⟨e,k,h⟩
  have : 0 < 2 ^ e * (6*k+1) := by positivity
  omega

private theorem at_double (n : ℕ) : positiveTerm (2*n) ↔ positiveTerm n := by
  constructor
  · rintro ⟨e,k,h⟩
    cases e with
    | zero => simp at h; omega
    | succ e => refine ⟨e,k,?_⟩; rw [pow_succ] at h; nlinarith
  · rintro ⟨e,k,rfl⟩
    exact ⟨e+1,k,by rw [pow_succ]; ring⟩

private theorem at_odd (n : ℕ) : positiveTerm (2*n+1) ↔ n % 3 = 0 := by
  constructor
  · rintro ⟨e,k,h⟩
    cases e with
    | zero => simp at h; omega
    | succ e =>
      rw [pow_succ, mul_comm (2^e) 2, mul_assoc] at h
      omega
  · intro h
    exact ⟨0,n/3,by simp; omega⟩

open Classical in
private theorem count_step (n : ℕ) :
    count (n+1) = count n + (if positiveTerm (n+1) then 1 else 0) := by
  classical
  exact Nat.count_succ positiveTerm (n+1)

private theorem count_zero : count 0 = 0 := by
  classical
  simp [count, Nat.count_succ, not_zero]

private theorem count_even (n : ℕ) : count (2*n) = count n + (n+2)/3 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, count_step, count_step (2*n), ih, count_step n]
    simp only [show 2*n+1+1 = 2*(n+1) by omega, at_double, at_odd]
    split_ifs <;> omega

private theorem count_odd (n : ℕ) : count (2*n+1) = count n + n/3 + 1 := by
  classical
  rw [count_step, count_even]
  simp only [at_odd]
  split_ifs <;> omega

private theorem count_bound (n : ℕ) : n ≤ 3 * count n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · omega
    have h := ih (n/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with hr | hr
    · rw [show n = 2*(n/2) by omega, count_even]; omega
    · rw [show n = 2*(n/2)+1 by omega, count_odd]; omega

private theorem bound_at_power (k : ℕ) : 2^k + k ≤ 3 * count (2^k) := by
  induction k with
  | zero => exact count_bound 1
  | succ k ih =>
    have h : ¬ 3 ∣ 2^k := fun d => (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
    rw [Nat.dvd_iff_mod_eq_zero] at h
    rw [pow_succ', count_even]
    omega

private theorem infinite_terms : (Set.ofPred positiveTerm).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  exact ⟨6*n+1, ⟨0,n,by simp⟩, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a260489.main := by
  classical
  constructor
  · intro i
    cases i with
    | zero => simp [a, term]
    | succ i =>
      have h := count_bound (Nat.nth positiveTerm i)
      have hc : count (Nat.nth positiveTerm i) = i+1 :=
        Nat.count_nth_succ_of_infinite infinite_terms i
      rw [hc] at h
      dsimp [a, term]
      omega
  · intro B
    let m := 2^(B+1)
    have hm : positiveTerm m := ⟨B+1,0,by simp [m]⟩
    refine ⟨Nat.count positiveTerm m + 1, ?_⟩
    have h := bound_at_power (B+1)
    change m + (B+1) ≤ 3 * count m at h
    have hc : count m = Nat.count positiveTerm m + 1 := by
      simp [count, Nat.count_succ, hm]
    rw [hc] at h
    simp only [a, term, Nat.nth_count hm, Nat.cast_add, Nat.cast_one]
    omega
