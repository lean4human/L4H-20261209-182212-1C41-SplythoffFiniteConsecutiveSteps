import Table
namespace Gap
variable {i j : ℕ}

theorem mx (e : i ≤ j) : X i ≤ X j := mono90 (a:=X) (fun k => (span k).1) e
theorem md (e : i ≤ j) : D i ≤ D j :=
  mono90 (a:=D) (fun k => Nat.lt_of_lt_of_le (by omega) (inc k)) e
theorem sx (e : i < j) : X i < X j := Nat.lt_of_lt_of_le (span i).1 (mx e)
theorem sd (e : i < j) : D i + 5 ≤ D j := Nat.le_trans (inc i) (md e)
theorem posX (i : ℕ) : 0 < X i := Nat.lt_of_lt_of_le (by decide : 0 < X 0) (mx (Nat.zero_le i))
theorem gapD (i : ℕ) : 5 ≤ D (i+1) := Nat.le_trans (by omega) (inc i)
theorem sy (e : i < j) : Y i + 6 ≤ Y j := by
  have := sx e
  have := sd (show i+1 < j+1 by omega)
  unfold Y
  omega

theorem ys (i y : ℕ) : y ∈ (state i).ys ↔ ∃ j, j < i ∧ y = Y j := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    change y ∈ Y i :: (state i).ys ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,h,e⟩)
      · exact ⟨i,by omega,e⟩
      exact ⟨j,by omega,e⟩
    rintro ⟨j,h,e⟩
    by_cases t : j=i
    · subst j; exact Or.inl e
    exact Or.inr ⟨j,by omega,e⟩

theorem nextX (i : ℕ) :
    X (i+1) = if X i+1 ∈ (state (i+1)).ys then X i+2 else X i+1 := rfl

theorem apart (i j : ℕ) : X i ≠ Y j := by
  by_cases h : i ≤ j
  · have := mx h
    have := gapD j
    unfold Y
    omega
  cases i with
  | zero => omega
  | succ i =>
    rw [nextX]
    split
    · next m =>
      obtain ⟨k,_,v⟩ := (ys _ _).mp m
      rcases Nat.lt_trichotomy k j with l|l|l
      · have := sy l; omega
      · subst k; omega
      have := sy l
      omega
    · next m =>
      intro eq
      exact m ((ys _ _).mpr ⟨j,by omega,eq⟩)

theorem cover (x : ℕ) (hx : 0 < x) : (∃ i, x = X i) ∨ (∃ i, x = Y i) := by
  have aux : ∀ t, 0 < t → ∃ i, X i ≤ t ∧ t < X (i+1) := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro _
      by_cases z : t=0
      · subst t; exact ⟨0,by decide,by decide⟩
      obtain ⟨i,a,b⟩ := ih (by omega)
      by_cases q : t+1 < X (i+1)
      · exact ⟨i,by omega,q⟩
      have := span (i+1)
      exact ⟨i+1,by omega,by omega⟩
  obtain ⟨i,l,b⟩ := aux x hx
  by_cases z : x=X i
  · exact Or.inl ⟨i,z⟩
  rw [nextX] at b
  split at b
  · next m =>
    obtain ⟨k,_,v⟩ := (ys _ _).mp m
    exact Or.inr ⟨k,by omega⟩
  omega

theorem lower (i t : ℕ) (lo : 5 ≤ t) (hi : t < D (i+1)) :
    (∃ j, j < i ∧ D (j+1) ≤ t ∧ t < D (j+1)+5) ∨
    (∃ j, j < i ∧ t < S j+5 ∧ S j < t+5 ∧ S j < X i+t) := by
  induction i with
  | zero => have v : D (0+1)=5 := rfl; omega
  | succ i ih =>
    by_cases b : t < D (i+1)
    · have := span i
      rcases ih b with ⟨j,l,a,c⟩|⟨j,l,a,c,d⟩
      · exact Or.inl ⟨j,by omega,a,c⟩
      exact Or.inr ⟨j,by omega,a,c,by omega⟩
    by_cases m : t < D (i+1)+5
    · exact Or.inl ⟨i,by omega,by omega,m⟩
    obtain ⟨j,l,a,c⟩ := data.least (i+1) t (by omega) hi
    have := sx l
    have := md (show j+1 ≤ i+1 by omega)
    right
    unfold S Y
    exact ⟨j,l,by omega,by omega,by omega⟩
end Gap
