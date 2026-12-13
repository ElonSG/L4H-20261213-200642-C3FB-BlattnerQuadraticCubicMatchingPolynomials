-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

open Polynomial BlattnerAffine BlattnerFoldCount BlattnerOrdered
open D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

private theorem blattnerContinuant_first (s : ℕ → ℤ) (i : ℕ) :
    (n : ℕ) →
    blattnerContinuant s i (n + 2) =
      blattnerContinuant s (i + 1) (n + 1) +
        C (s i) * X * blattnerContinuant s (i + 2) n
  | 0 => by simp [blattnerContinuant]
  | 1 => by
    simp only [blattnerContinuant, Nat.add_zero, mul_one]
    ring
  | n + 2 => by
    calc
      _ = blattnerContinuant s i (n + 3) +
          C (s (i + (n + 2))) * X * blattnerContinuant s i (n + 2) := rfl
      _ = _ := by
        rw [blattnerContinuant_first s i (n + 1), blattnerContinuant_first s i n]
        let a := C (s (i + (n + 2))) * X
        let b := C (s i) * X
        let p := blattnerContinuant s (i + 1) (n + 2)
        let q := blattnerContinuant s (i + 1) (n + 1)
        let r := blattnerContinuant s (i + 2) (n + 1)
        let t := blattnerContinuant s (i + 2) n
        have hp : blattnerContinuant s (i + 1) (n + 3) = p + a * q := by
          have hidx : i + 1 + (n + 1) = i + (n + 2) := by omega
          change blattnerContinuant s (i + 1) (n + 2) +
            C (s (i + 1 + (n + 1))) * X * blattnerContinuant s (i + 1) (n + 1) = _
          simp only [hidx]
        have hr : blattnerContinuant s (i + 2) (n + 2) = r + a * t := by
          have hidx : i + 2 + n = i + (n + 2) := by omega
          change blattnerContinuant s (i + 2) (n + 1) +
            C (s (i + 2 + n)) * X * blattnerContinuant s (i + 2) n = _
          simp only [hidx]
        rw [hp, hr]
        change (p + b * r) + a * (q + b * t) = p + a * q + b * (r + a * t)
        ring

private theorem blattnerContinuant_upstream (s : ℕ → ℤ) :
    (n i : ℕ) → blattnerContinuant s i n = signed s i n
  | 0, i => by simp [blattnerContinuant, signed]
  | 1, i => by simp [blattnerContinuant, signed]
  | n + 2, i => by
    first
    | rw [blattnerContinuant, blattnerContinuant_upstream s (n + 1) i,
        blattnerContinuant_upstream s n i]
      simp [signed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> ring
      done
    | rw [blattnerContinuant_first, blattnerContinuant_upstream s (n + 1) (i + 1),
        blattnerContinuant_upstream s n (i + 2)]
      simp [signed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> ring
      done

private theorem blattnerContinuant_congr (s t : ℕ → ℤ) :
    (n : ℕ) → (∀ j, j + 1 < n → s j = t j) →
      blattnerContinuant s 0 n = blattnerContinuant t 0 n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => by
    have hn : s n = t n := h n (by omega)
    have hprev (j : ℕ) (hj : j + 1 < n + 1) : s j = t j :=
      h j (by omega)
    have hprevprev (j : ℕ) (hj : j + 1 < n) : s j = t j :=
      h j (by omega)
    simp only [blattnerContinuant, Nat.zero_add]
    rw [hn, blattnerContinuant_congr s t (n + 1) hprev,
      blattnerContinuant_congr s t n hprevprev]

private theorem blattnerDegree_upstream (K : ℕ) (w : BlattnerSignWord K) :
    blattnerDegree K w = degree K w := by
  change (blattnerContinuant (blattnerEdgeSign w) 0 (2 ^ K - 1)).natDegree =
    (signed (edgeSign w) 0 (2 ^ K - 1)).natDegree
  rw [← blattnerContinuant_upstream]
  have h (j : ℕ) (hj : j + 1 < 2 ^ K - 1) :
      blattnerEdgeSign w j = edgeSign w j := by
    have hbound : j < 2 ^ K - 2 := by omega
    cases hw : w ⟨j, hbound⟩ <;> simp [blattnerEdgeSign, edgeSign, sign, hbound, hw]
  rw [blattnerContinuant_congr _ _ _ h]

private theorem blattnerZeroMultiplicity_upstream (K : ℕ) (w : BlattnerSignWord K) :
    blattnerZeroMultiplicity K w = zeroMultiplicity K w := by
  have hentry : blattnerEntry w = entry w := rfl
  have hmat : blattnerTridiagonal (2 ^ K - 1) (entry w) =
      corlessMatrix (2 ^ K - 1) (entry w) := by
    apply Matrix.ext
    intro row col
    simp only [blattnerTridiagonal, corlessMatrix, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  simp only [blattnerZeroMultiplicity, zeroMultiplicity, hentry, hmat]

theorem wishpool_solution : wishpool_target_prop := by
  intro K hK
  simpa only [blattnerDegree_upstream, blattnerZeroMultiplicity_upstream] using
    D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture.result K hK
