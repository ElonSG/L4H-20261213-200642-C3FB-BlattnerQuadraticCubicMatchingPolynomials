-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
-- Marcel Blattner posed the conjecture. The pinned TrureTuring proof supplies all three clauses.
import Target
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

open D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

private theorem blattnerContinuant_eq_signed (s : ℕ → ℤ) (offset : ℕ) :
    ∀ n, blattnerContinuant s offset n = BlattnerContinuants.signed s offset n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [blattnerContinuant, BlattnerContinuants.signed_step,
      blattnerContinuant_eq_signed s offset (n+1),
      blattnerContinuant_eq_signed s offset n]

private theorem blattnerDegree_eq (K : ℕ) (w : BlattnerSignWord K) :
    blattnerDegree K w = degree K w := by
  unfold blattnerDegree degree BlattnerOrdered.polynomial BlattnerAffine.matchingPolynomial
  rw [blattnerContinuant_eq_signed]
  rfl

private theorem blattnerTridiagonal_eq (m : ℕ) (u : ℕ → ℂ) :
    blattnerTridiagonal m u = BlattnerAffine.corlessMatrix m u := by
  ext i j
  unfold blattnerTridiagonal BlattnerAffine.corlessMatrix
  simp only [eq_comm]

private theorem blattnerZeroMultiplicity_eq (K : ℕ) (w : BlattnerSignWord K) :
    blattnerZeroMultiplicity K w = zeroMultiplicity K w := by
  unfold blattnerZeroMultiplicity zeroMultiplicity
  rw [blattnerTridiagonal_eq]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro K hK
  simpa only [blattnerDegree_eq, blattnerZeroMultiplicity_eq] using result K hK
