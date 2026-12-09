import Mathlib

def SplythoffSteps.orientedMove (a : ℕ) (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 < p.2) ∨
  (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ≤ p.1 ∧ s ≤ p.2 ∧
    |(r : ℤ) - (s : ℤ)| < (a : ℤ) ∧
    (q = (p.1 - r, p.2 - s) ∨
      ((r = p.1 ∨ s = p.2) ∧ 0 < q.1 ∧ 0 < q.2 ∧
        q.1 + q.2 = (p.1 - r) + (p.2 - s))))

def SplythoffSteps.move (a : ℕ) (p q : ℕ × ℕ) : Prop :=
  SplythoffSteps.orientedMove a p q ∨ SplythoffSteps.orientedMove a p (q.2, q.1)

private theorem SplythoffSteps.orientedMoveDecreases (a : ℕ) (p q : ℕ × ℕ)
    (h : SplythoffSteps.orientedMove a p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨r, s, hr, hs, hrp, hsp, _, hresult⟩
  · omega
  · omega
  · rcases hresult with hsubtract | ⟨_, _, _, hsum⟩
    · rw [hsubtract]
      change (p.1 - r) + (p.2 - s) < p.1 + p.2
      omega
    · omega

private theorem SplythoffSteps.moveDecreases (a : ℕ) (p q : ℕ × ℕ)
    (h : SplythoffSteps.move a p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with h | h
  · exact SplythoffSteps.orientedMoveDecreases a p q h
  · simpa [Nat.add_comm] using SplythoffSteps.orientedMoveDecreases a p (q.2, q.1) h

noncomputable def SplythoffSteps.losing (a : ℕ) : ℕ × ℕ → Prop :=
  (measure (fun p : ℕ × ℕ => p.1 + p.2)).wf.fix (C := fun _ => Prop)
    (fun p smaller =>
      ∀ (q : ℕ × ℕ) (h : SplythoffSteps.move a p q),
        ¬ smaller q (SplythoffSteps.moveDecreases a p q h))

def SplythoffSteps.inTable (a : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 ≤ p.2 ∧ SplythoffSteps.losing a p

def SplythoffSteps.consecutive (a : ℕ) (p q : ℕ × ℕ) : Prop :=
  SplythoffSteps.inTable a p ∧ SplythoffSteps.inTable a q ∧ p.1 < q.1 ∧
    ¬ ∃ m : ℕ × ℕ, SplythoffSteps.inTable a m ∧ p.1 < m.1 ∧ m.1 < q.1

def SplythoffSteps.step (p q : ℕ × ℕ) : ℤ × ℤ :=
  ((q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ))

def wishpool_target_prop : Prop :=
  ∀ a : ℕ, 0 < a →
    Set.Finite {d : ℤ × ℤ | ∃ p q : ℕ × ℕ,
      SplythoffSteps.consecutive a p q ∧ d = SplythoffSteps.step p q}
