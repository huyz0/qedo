---- MODULE unicode ----
Sets ≜ ∀ x ∈ ℕ : ∃ y ∈ ℤ : (x ≤ y ∧ y ≥ x) ∨ ¬ (x ≠ y)
Lists ≜
  ∧ a ∪ b ⊆ c
  /\ d ∩ e
  ∧ A × B
Arrows ≜ ⟨[S → T], [x ∈ S ↦ 1], a ⇒ b, a ⇔ b, a ↝ b⟩
Actions ≜ □[A]_x ∧ ◇⟨A⟩_x
Labels ≜ l ∷ a
Copy ≜ INSTANCE M WITH a ← b
====
