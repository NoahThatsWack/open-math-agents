import OMAStatements.S_oeis_a355339
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace OMA
open S_oeis_a355339

private theorem step (n : ℕ) (k : ℤ) :
    row (n + 2) k = row (n + 1) (k - 2) + row (n + 1) (k + 2) +
      row n (k - 1) + row n (k + 1) := by
  rw [row]

/-- Splitting the knight recurrence by the parities of both coordinates. -/
private theorem doubled (n : ℕ) :
    (∀ k : ℤ, row (2*n+1) (2*k) % 2 = (row n (k-1) + row n (k+1)) % 2) ∧
    (∀ k : ℤ, row (2*n+1) (2*k+1) % 2 = 0) ∧
    (∀ k : ℤ, row (2*n+2) (2*k) % 2 = row (n+1) k % 2) ∧
    (∀ k : ℤ, row (2*n+2) (2*k+1) % 2 = (row n k + row n (k+1)) % 2) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k <;> simp only [row] <;> split_ifs <;> omega
  | succ n ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih
    have oddEven (k : ℤ) :
        row (2*(n+1)+1) (2*k) % 2 = (row (n+1) (k-1) + row (n+1) (k+1)) % 2 := by
      have h := step (2*n+1) (2*k)
      have e₁ := hc (k-1)
      have e₂ := hc (k+1)
      have o₁ := hb (k-1)
      have o₂ := hb k
      ring_nf at *
      omega
    have oddOdd (k : ℤ) : row (2*(n+1)+1) (2*k+1) % 2 = 0 := by
      have h := step (2*n+1) (2*k+1)
      have o₁ := hd (k-1)
      have o₂ := hd (k+1)
      have e₁ := ha k
      have e₂ := ha (k+1)
      ring_nf at *
      omega
    refine ⟨oddEven, oddOdd, ?_, ?_⟩
    · intro k
      have h := step (2*n+2) (2*k)
      have g := step n k
      have e₁ := oddEven (k-1)
      have e₂ := oddEven (k+1)
      have o₁ := hd (k-1)
      have o₂ := hd k
      ring_nf at *
      omega
    · intro k
      have h := step (2*n+2) (2*k+1)
      have o₁ := oddOdd (k-1)
      have o₂ := oddOdd (k+1)
      have e₁ := hc k
      have e₂ := hc (k+1)
      ring_nf at *
      omega

private theorem reflectRow (n : ℕ) (k : ℤ) : row n (-k) = row n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [row]
  | one => simp only [row]; split_ifs <;> omega
  | more n hn hn' =>
    have h := step n (-k)
    have g := step n k
    have a := hn' (k-2)
    have b := hn' (k+2)
    have c := hn (k-1)
    have d := hn (k+1)
    ring_nf at *
    omega

private theorem center (n : ℕ) : row (n+1) 0 % 2 = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    have h := step n 0
    have a := reflectRow n 1
    have b := reflectRow (n+1) 2
    change row (n+2) 0 % 2 = 0
    simp only [zero_sub, zero_add] at h
    rw [a, b] at h
    omega

private theorem edge (n : ℕ) : row n 1 % 2 = 1 ↔ ∃ k : ℕ, n+2 = 2^(k+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
    · subst n
      cases m with
      | zero =>
        constructor
        · intro h
          norm_num [row] at h
        · rintro ⟨k, hk⟩
          rw [pow_add] at hk
          omega
      | succ m =>
        cases m with
        | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
        | succ m =>
          have h := (doubled (m+1)).2.2.2 0
          have hzero := center m
          have hin := ih (m+1) (by omega)
          simp only [mul_zero, zero_add] at h
          rw [show 2*(m+1)+2 = 2*(m+1+1) by omega] at h
          constructor
          · intro h1
            have hm : row (m+1) 1 % 2 = 1 := by omega
            obtain ⟨k,hk⟩ := hin.mp hm
            refine ⟨k+1, ?_⟩
            rw [show k+1+2 = (k+2)+1 by omega, pow_succ]
            omega
          · rintro ⟨k,hk⟩
            cases k with
            | zero => norm_num at hk; omega
            | succ k =>
              rw [show k+1+2 = (k+2)+1 by omega, pow_succ] at hk
              have hm := hin.mpr ⟨k, by omega⟩
              omega
    · subst n
      have h := (doubled m).2.1 0
      simp only [mul_zero, zero_add] at h
      constructor
      · omega
      · rintro ⟨k,hk⟩
        rw [pow_add] at hk
        omega

end OMA

open OMA OMA.S_oeis_a355339

theorem OMA.solution : type_of% @OMA.S_oeis_a355339.main := by
  intro n
  have h := edge n
  have hr := reflectRow n 1
  constructor
  · rintro ⟨_, _, ho⟩
    have ⟨k, hk⟩ := h.mp (Nat.odd_iff.mp ho)
    refine ⟨?_, k+2, hk⟩
    rw [pow_add] at hk
    omega
  · rintro ⟨hn, k, hk⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h2 : 2 ≤ k := by
      by_contra! hlt
      interval_cases k <;> norm_num at hk
      omega
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h2
    have ho := Nat.odd_iff.mpr (h.mpr ⟨l, by rw [hk, hl, Nat.add_comm 2 l]⟩)
    exact ⟨Nat.even_iff.mpr (center j), hr ▸ ho, ho⟩
