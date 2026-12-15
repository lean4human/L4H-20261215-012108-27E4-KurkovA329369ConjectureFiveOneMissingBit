import Mathlib

open scoped BigOperators

/-- OEIS A329369 with the shortest binary width for positive indices. -/
noncomputable def kurkovA329369ConjectureFiveTerm (q : ℕ) : ℕ :=
  if q = 0 then 1
  else
    let width := q.log2 + 1
    Nat.card {σ : Equiv.Perm (Fin (width + 1)) //
      ∀ j : Fin (width + 1), j < σ j ↔
        j.val < width ∧ q.testBit (width - 1 - j.val) = true}

/-- Second-kind Stirling numbers on natural indices. -/
def kurkovA329369ConjectureFiveStirlingNat : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    (k + 1) * kurkovA329369ConjectureFiveStirlingNat n (k + 1) +
      kurkovA329369ConjectureFiveStirlingNat n k

/-- The second index can be negative in the printed formula. -/
def kurkovA329369ConjectureFiveStirling (n : ℕ) (k : ℤ) : ℚ :=
  if k < 0 then 0 else (kurkovA329369ConjectureFiveStirlingNat n k.toNat : ℚ)

/-- Mikhail Kurkov, OEIS A329369, Conjecture 5. -/
def wishpool_target_prop : Prop :=
  ∀ n m p : ℕ, 2 < n → 0 < p → p < n - 1 →
    (kurkovA329369ConjectureFiveTerm (2 ^ m * (2 ^ n - 2 ^ p - 1)) : ℚ) =
      ∑ i ∈ Finset.Icc 1 n,
        (i.factorial : ℚ) * (i : ℚ) ^ m * (-1 : ℚ) ^ (n - i) *
          (((i : ℚ) - (p : ℚ) + 1) * kurkovA329369ConjectureFiveStirling n (i : ℤ) -
            kurkovA329369ConjectureFiveStirling (n - p) ((i : ℤ) - (p : ℤ)) +
            ∑ j ∈ Finset.range (p - 1),
              ((p : ℚ) - (j : ℚ) - 1) *
                kurkovA329369ConjectureFiveStirling (n - p) ((i : ℤ) - (j : ℤ)) /
                (j.factorial : ℚ) *
                (∑ k ∈ Finset.range (j + 1),
                  ((i : ℚ) - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k))
