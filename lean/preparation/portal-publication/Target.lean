import Mathlib

def wishpool_target_prop : Prop := (
∀ r : ℕ, 4 ≤ r →
  let powerful : ℕ → Prop := fun n =>
    ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ r ∣ n
  {S : Finset ℕ | S.card = r - 2 ∧
    (∀ d : ℕ, (∀ a ∈ S, d ∣ a) → d = 1) ∧
    powerful (S.sum id) ∧
    (∀ a ∈ S, 0 < a ∧ powerful a)}.Finite
)
