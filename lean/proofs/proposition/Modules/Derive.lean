import Growth
namespace Gap
structure Greedy (d x : ℕ → ℕ) : Prop where
  zero : d 0 = 0
  one : d 1 = 5
  two : d 2 = 12
  low : x 0 = 1
  second : x 1 = 2
  seed : 35 ≤ d 14 - d 13
  span : ∀ i, x i < x (i+1) ∧ x (i+1) ≤ x i + 2
  inc : ∀ i, d i + 5 ≤ d (i+1)
  free : ∀ i j, j < i → d (i+1) + 5 ≤ 2*x j + d (j+1) ∨
      2*x j + d (j+1) + 5 ≤ d (i+1)
  least : ∀ i t, d i + 5 ≤ t → t < d (i+1) →
    ∃ j, j < i ∧ t < 2*x j + d (j+1) + 5 ∧ 2*x j + d (j+1) < t+5

variable {d x : ℕ → ℕ}
def total (d x : ℕ → ℕ) (j : ℕ) := 2*x j + d (j+1)
theorem mono90 {a : ℕ → ℕ} (h : ∀ i, a i < a (i+1)) {i j : ℕ} (l : i ≤ j) :
    a i ≤ a j := by
  induction j,l using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (h j))

theorem greedyLaws (h : Greedy d x) : Laws d (total d x) := by
  have md : ∀ i, d i < d (i+1) := by intro i; have := h.inc i; omega
  have ms : ∀ i, total d x i < total d x (i+1) := by
    intro i
    have := h.span i
    have := md (i+1)
    unfold total
    omega
  have empty : ∀ j t, total d x j + 5 ≤ t → t + 5 ≤ total d x (j+1) →
      ∀ i, d i + 5 ≤ t → d (i+1) ≤ t := by
    intro j t a b i l
    apply Nat.le_of_not_gt
    intro c
    obtain ⟨k,_,r,q⟩ := h.least i t l c
    change t < total d x k + 5 at r
    change total d x k < t+5 at q
    by_cases z : k ≤ j
    · have := mono90 ms z
      omega
    have := mono90 ms (show j+1 ≤ k by omega)
    omega
  have base : total d x 0 = 7 := by
    change 2*x 0 + d 1 = 7
    rw [h.low,h.one]
  have second : total d x 1 = 16 := by
    change 2*x 1 + d 2 = 16
    rw [h.second,h.two]
  have avoid : ∀ i j, 2 ≤ j → d i + 5 ≤ total d x j ∨ total d x j + 5 ≤ d i := by
    intro i j l
    by_cases z : j+1 < i
    · cases i with
      | zero => omega
      | succ i => exact h.free i j (by omega)
    have v := mono90 md (show i ≤ j+1 by omega)
    have u := mono90 (a:=x) (fun k => (h.span k).1) l
    have bounds : x 1 < x 2 ∧ x 2 ≤ x 1 + 2 := h.span 1
    have := h.second
    unfold total
    omega
  refine ⟨h.zero,h.one,h.seed,h.inc,?_,?_,h.two,base,second,avoid,?_,?_⟩
  · intro i
    have := h.span i
    have inc : d (i+1)+5 ≤ d (i+2) := h.inc (i+1)
    unfold total
    rw [show i+1+1=i+2 by rfl]
    omega
  · intro i eq
    have := h.span i
    unfold total
    rw [show i+1+1=i+2 by rfl]
    omega
  · intro i j l r
    have := empty j (d i+5) l r i (Nat.le_refl _)
    have := h.inc i
    omega
  intro j wide
  have big : 2 ≤ j := by
    have bounds : x 1 < x 2 ∧ x 2 ≤ x 1 + 2 := h.span 1
    by_cases z : j=0
    · subst j
      change 20 ≤ total d x 1 - total d x 0 at wide
      omega
    by_cases y : j=1
    · subst j
      change 20 ≤ total d x 2 - total d x 1 at wide
      have := h.least 2 21 (by rw [h.two]; decide)
      have d3 : d 3 ≤ 21 := by
        apply Nat.le_of_not_gt
        intro gt
        obtain ⟨k,lk,r,_⟩ := this gt
        change 21 < total d x k + 5 at r
        have := mono90 ms (show k ≤ 1 by omega)
        omega
      have e : total d x 2 ≤ 29 := by
        change 2*x 2 + d 3 ≤ 29
        have := h.second
        omega
      omega
    omega
  have cross : ∀ t, ∃ i, d i ≤ t ∧ t < d (i+1) := by
    intro t
    induction t with
    | zero => exact ⟨0,Nat.le_of_eq h.zero,by rw [show 0+1=1 by rfl,h.one]; decide⟩
    | succ t ih =>
      obtain ⟨i,l,b⟩ := ih
      by_cases q : t+1 < d (i+1)
      · exact ⟨i,by omega,q⟩
      have := md (i+1)
      exact ⟨i+1,by omega,by omega⟩
  obtain ⟨i,a,b⟩ := cross (total d x j)
  have := avoid i j big
  have := avoid (i+1) j big
  have := empty j (total d x j + 5) (by omega) (by omega) i (by omega)
  exact ⟨i+1,by omega,by omega⟩
end Gap
