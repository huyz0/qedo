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
Olds ≜ [f EXCEPT ![1] = {<<a, <<@>>, b>> \in S, <<@>>}, ![2] = {<<a>> \in S, @}, ![3] = {@ \in S}, ![4] = f[a, @ \in S]]
====
