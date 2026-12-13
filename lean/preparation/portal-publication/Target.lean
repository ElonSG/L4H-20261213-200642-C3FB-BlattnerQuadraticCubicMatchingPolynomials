import Mathlib

abbrev BlattnerSignWord (K : ℕ) := Fin (2 ^ K - 2) → Bool

def blattnerEdgeSign {K : ℕ} (w : BlattnerSignWord K) (j : ℕ) : ℤ :=
  if hj : j < 2 ^ K - 2 then
    if w ⟨j, hj⟩ then 1 else -1
  else 1

noncomputable def blattnerContinuant (s : ℕ → ℤ) (offset : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    blattnerContinuant s offset (n + 1) +
      Polynomial.C (s (offset + n)) * Polynomial.X * blattnerContinuant s offset n

noncomputable def blattnerDegree (K : ℕ) (w : BlattnerSignWord K) : ℕ :=
  (blattnerContinuant (blattnerEdgeSign w) 0 (2 ^ K - 1)).natDegree

def blattnerEntry {K : ℕ} (w : BlattnerSignWord K) (j : ℕ) : ℂ :=
  if hj : j < 2 ^ K - 2 then
    if w ⟨j, hj⟩ then 1 else Complex.I
  else 1

noncomputable def blattnerTridiagonal (m : ℕ) (u : ℕ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun row col =>
    if col.val = row.val + 1 then u row.val
    else if row.val = col.val + 1 then -u col.val
    else 0

noncomputable def blattnerZeroMultiplicity (K : ℕ) (w : BlattnerSignWord K) : ℕ :=
  (blattnerTridiagonal (2 ^ K - 1) (blattnerEntry w)).charpoly.rootMultiplicity 0

def wishpool_target_prop : Prop :=
  ∀ K : ℕ, 4 ≤ K →
    Nat.card {w : BlattnerSignWord K // blattnerDegree K w = 2} = 3 * 2 ^ (K - 1) ∧
    (∀ w : BlattnerSignWord K, blattnerDegree K w ≠ 3) ∧
    (∀ w : BlattnerSignWord K, blattnerZeroMultiplicity K w ≠ (2 ^ K - 1) - 6)
