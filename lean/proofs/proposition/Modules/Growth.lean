import Mathlib.Data.Nat.Basic
namespace Gap
structure Laws (d s : ℕ → ℕ) : Prop where
  start : d 0 = 0
  first : d 1 = 5
  seed : 35 ≤ d 14 - d 13
  step : ∀ i, d i + 5 ≤ d (i+1)
  rise : ∀ i, s i + (d (i+2) - d (i+1)) + 2 ≤ s (i+1)
  slow : ∀ i, d (i+2) = d (i+1) + 5 → s (i+1) ≤ s i + 9
  early : d 2 = 12
  base : s 0 = 7
  next : s 1 = 16
  avoid : ∀ i j, 2 ≤ j → d i + 5 ≤ s j ∨ s j + 5 ≤ d i
  fill : ∀ i j, s j + 5 ≤ d i + 5 → d i + 10 ≤ s (j+1) → d (i+1) = d i + 5
  enter : ∀ j, 20 ≤ s (j+1) - s j →
    ∃ i, s j + 5 ≤ d i ∧ d i ≤ s j + 9

variable {d s : ℕ → ℕ}
theorem chain (h : Laws d s) (i k : ℕ) (n : ℕ)
    (big : 2 ≤ i) (a : s k + 5 ≤ d (i+1)) (b : d (i+1) + 5*n + 5 ≤ s (k+1)) :
    d (i+1+n) = d (i+1) + 5*n ∧ s i + 7*n ≤ s (i+n) ∧
    ∀ m, m ≤ n → ∀ j, d j + 5 ≤ s i ∨ s (i+m) + 5 ≤ d j := by
  induction n with
  | zero =>
    refine ⟨by simp,by simp,?_⟩
    intro m hm j
    have : m=0 := by omega
    subst m
    exact h.avoid j i big
  | succ n ih =>
    obtain ⟨e,r,g⟩ := ih (by omega)
    have t := h.fill (i+1+n) k (by omega) (by omega)
    rw [show i+1+n=i+n+1 by omega] at t e
    have u := h.rise (i+n)
    have v := h.slow (i+n) t
    rw [t] at u
    rw [show i+1+n.succ=i+n+1+1 by omega,show i+n.succ=i+n+1 by omega]
    refine ⟨by omega,by omega,?_⟩
    intro m hm j
    by_cases l : m ≤ n
    · exact g m l j
    have e' : i + m = i + n + 1 := by omega
    rw [e']
    have := g n le_rfl j
    have := h.avoid j (i+n+1) (by omega)
    omega

theorem cross (h : Laws d s) (i : ℕ) :
    ∃ j, d j ≤ s i ∧ s i < d (j+1) := by
  have aux : ∀ t : ℕ, ∃ j, d j ≤ t ∧ t < d (j+1) := by
    intro t
    induction t with
    | zero =>
      have := h.step 0
      have := h.start
      exact ⟨0,by omega,by omega⟩
    | succ t ih =>
      obtain ⟨j,a,b⟩ := ih
      by_cases e : t+1 < d (j+1)
      · exact ⟨j,by omega,e⟩
      have := h.step (j+1)
      exact ⟨j+1,by omega,by omega⟩
  exact aux (s i)

theorem grow (h : Laws d s) (k : ℕ) (large : 35 ≤ d (k+2)-d (k+1)) :
    ∃ j, d (k+2)-d (k+1) < d (j+2)-d (j+1) := by
  have r := h.rise k
  obtain ⟨u,l,b⟩ := h.enter k (by omega)
  have low : ∀ v, 7 ≤ s v := by
    intro v
    induction v with
    | zero => exact Nat.le_of_eq h.base.symm
    | succ v ih => have := h.rise v; omega
  have sk : 14 ≤ s k := by
    cases k with
    | zero =>
      change 35 ≤ d 2 - d 1 at large
      rw [h.first,h.early] at large
      omega
    | succ k =>
      have step : d (k+1) + 5 ≤ d (k+2) := h.step (k+1)
      have := h.rise k
      have := low k
      omega
  have pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,h.start] at l
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change s k + 5 ≤ d (i+1) at l
  change d (i+1) ≤ s k + 9 at b
  have big : 2 ≤ i := by
    by_cases z : i=0
    · subst i; change s k + 5 ≤ d 1 at l; rw [h.first] at l; omega
    by_cases y : i=1
    · subst i; change s k + 5 ≤ d 2 at l; rw [h.early] at l; omega
    omega
  let n := (s (k+1)-d (i+1)-5)/5
  obtain ⟨_,m,g⟩ := chain h i k n big l (by unfold n; omega)
  obtain ⟨j,x,y⟩ := cross h i
  have a := h.avoid j i big
  have c := g n le_rfl (j+1)
  have z := h.avoid (j+1) i big
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro hj
    have : j=0 := by omega
    subst j
    change s i < d 1 at y
    rw [h.first] at y
    have := low i
    omega
  refine ⟨j-1,?_⟩
  rw [show j-1+2=j+1 by omega,show j-1+1=j by omega]
  have t : 5*n + 4 ≥ s (k+1)-d (i+1)-5 := by unfold n; omega
  omega

theorem unbounded (h : Laws d s) (N : ℕ) : ∃ i, N+35 ≤ d (i+2)-d (i+1) := by
  induction N with
  | zero => exact ⟨12,h.seed⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := grow h i (by omega)
    exact ⟨j,by omega⟩
end Gap
