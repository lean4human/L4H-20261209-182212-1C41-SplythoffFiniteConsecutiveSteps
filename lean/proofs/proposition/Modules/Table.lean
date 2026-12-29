import Derive
namespace Gap
structure State where
  x : ℕ
  d : ℕ
  ys : List ℕ
  sums : List ℕ

def seek (l : List ℕ) (t fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => t
  | n+1 => if l.any (fun s => decide (s < t+5 ∧ t < s+5)) then seek l (t+1) n else t

def advance (p : State) : State :=
  let y := p.x+p.d
  let s := p.x+y
  let ys := y::p.ys
  let sums := s::p.sums
  ⟨if p.x+1 ∈ ys then p.x+2 else p.x+1,seek sums (p.d+5) s,ys,sums⟩

def state : ℕ → State
  | 0 => ⟨1,5,[],[]⟩
  | i+1 => advance (state i)
def X (i : ℕ) := (state i).x
def D : ℕ → ℕ
  | 0 => 0
  | i+1 => (state i).d
def Y (i : ℕ) := X i + D (i+1)
def S (i : ℕ) := X i + Y i

theorem seekSpec (l : List ℕ) (t n : ℕ) (bound : ∀ s ∈ l, s+5 ≤ t+n) :
    t ≤ seek l t n ∧ (∀ s ∈ l, s + 5 ≤ seek l t n ∨ seek l t n + 5 ≤ s) ∧
    ∀ u, t ≤ u → u < seek l t n → ∃ s ∈ l, u < s+5 ∧ s < u+5 := by
  induction n generalizing t with
  | zero =>
    rw [seek]
    exact ⟨le_rfl,fun s hs => Or.inl (bound s hs),fun u hu lt => by omega⟩
  | succ n ih =>
    rw [seek]
    split
    · next a =>
      obtain ⟨v,hv,e⟩ := List.any_eq_true.mp a
      simp only [decide_eq_true_eq] at e
      obtain ⟨r,g,k⟩ := ih (t+1) (by intro s hs; have := bound s hs; omega)
      refine ⟨by omega,g,?_⟩
      intro u l b
      by_cases m : u=t
      · exact ⟨v,hv,by omega,by omega⟩
      exact k u (by omega) b
    · next a =>
      refine ⟨le_rfl,?_,fun u hu lt => by omega⟩
      intro s hs
      by_cases r : s+5 ≤ t
      · exact Or.inl r
      right
      apply Nat.le_of_not_gt
      intro w
      exact a (List.any_eq_true.mpr ⟨s,hs,decide_eq_true (And.intro w (by omega))⟩)

theorem history (i s : ℕ) : s ∈ (state i).sums ↔ ∃ j, j < i ∧ s = S j := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    change s ∈ S i :: (state i).sums ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,h,e⟩)
      · exact ⟨i,by omega,e⟩
      exact ⟨j,by omega,e⟩
    rintro ⟨j,h,e⟩
    by_cases t : j=i
    · subst j; exact Or.inl e
    exact Or.inr ⟨j,by omega,e⟩

theorem span (i : ℕ) : X i < X (i+1) ∧ X (i+1) ≤ X i + 2 := by
  unfold X
  rw [state]
  simp only [advance]
  split <;> omega

theorem seekLower (l : List ℕ) (t n : ℕ) : t ≤ seek l t n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl t
  | succ n ih =>
    rw [seek]
    split
    · exact Nat.le_trans (Nat.le_succ t) (ih _)
    exact Nat.le_refl t

theorem inc (i : ℕ) : D i + 5 ≤ D (i+1) := by
  cases i with
  | zero => decide
  | succ i => exact seekLower (state (i+1)).sums (D (i+1)+5) (S i)

theorem data : Greedy D X := by
  have md : ∀ i, D i < D (i+1) := fun i => Nat.lt_of_lt_of_le (by omega) (inc i)
  have ms : ∀ i, S i < S (i+1) := by
    intro i
    have := md (i+1)
    have := span i
    unfold S Y
    omega
  have aux : ∀ i, (∀ s ∈ (state i).sums, s+5 ≤ D (i+1) ∨ D (i+1)+5 ≤ s) ∧
      ∀ u, D i + 5 ≤ u → u < D (i+1) → ∃ s ∈ (state i).sums, u < s+5 ∧ s < u+5 := by
    intro i
    cases i with
    | zero => simp [state,D]
    | succ i =>
      apply (seekSpec (state (i+1)).sums (D (i+1)+5) (S i) ?_).2
      intro s hs
      obtain ⟨j,h,rfl⟩ := (history _ _).mp hs
      have := mono90 ms (show j ≤ i by omega)
      omega
  refine ⟨rfl,rfl,by decide,rfl,by decide,by decide,span,inc,?_,?_⟩
  · intro i j l
    have := (aux i).1 (S j) ((history i _).mpr ⟨j,l,rfl⟩)
    unfold S Y at this
    omega
  intro i u a b
  obtain ⟨s,h,g,k⟩ := (aux i).2 u a b
  obtain ⟨j,l,rfl⟩ := (history _ _).mp h
  unfold S Y at g k
  exact ⟨j,l,by omega,by omega⟩

theorem jumps (N : ℕ) : ∃ i, N+35 ≤ D (i+2)-D (i+1) :=
  unbounded (greedyLaws data) N
end Gap
