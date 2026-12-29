import Target
namespace Gap
open SplythoffSteps
variable {x y u v : ℕ}
theorem flipO (h : orientedMove 5 (x,y) (u,v)) :
    orientedMove 5 (y,x) (v,u) := by
  simp only [orientedMove,Prod.mk.injEq] at *
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨r,s,a,b,c,d,e,g⟩
  · exact Or.inr (Or.inl ⟨b,a⟩)
  · exact Or.inl ⟨b,a⟩
  exact Or.inr (Or.inr ⟨s,r,b,a,d,c,by rwa [abs_sub_comm],by omega⟩)

theorem flipM (h : move 5 (x,y) (u,v)) : move 5 (y,x) (u,v) := by
  rcases h with a|a
  · exact Or.inr (flipO a)
  exact Or.inl (flipO a)

theorem down (h : move 5 (x,y) (u,v)) : u+v < x+y := by
  simp only [move,orientedMove,Prod.mk.injEq] at h
  rcases h with h|h <;>
    rcases h with _|_|⟨r,s,a,b,c,d,e,g⟩ <;> omega

theorem game (p : ℕ × ℕ) :
    losing 5 p ↔ ∀ q, move 5 p q → ¬ losing 5 q := by
  unfold losing
  rw [WellFounded.fix_eq (measure (fun p : ℕ × ℕ => p.1 + p.2)).wf _ p]

theorem disjoint (p : x+5 ≤ y) (q : u ≤ v)
    (a : x ≠ u) (b : x ≠ v) (c : y ≠ u) (d : y ≠ v)
    (e : v+x+5 ≤ y+u ∨ y+u+5 ≤ v+x)
    (g : u+v+x+5 ≤ y ∨ y+5 ≤ u+v+x)
    (h : move 5 (x,y) (u,v)) : False := by
  simp only [move,orientedMove,Prod.mk.injEq] at h
  rcases h with h|h <;>
    rcases h with _|_|⟨r,s,hr,hs,lr,ls,z,w⟩
  all_goals try omega
  all_goals rw [abs_lt] at z
  all_goals omega

theorem land (p : 0 < u) (q : 0 < v)
    (e : u+v < y) (b : u+v+x < y+5) (c : y < u+v+x+5)
    (z : 0 < x) : move 5 (x,y) (u,v) := by
  left; right; right
  refine ⟨x,y-(u+v),z,by omega,le_rfl,by simp,?_,Or.inr ⟨Or.inl rfl,p,q,?_⟩⟩
  · rw [abs_lt]; constructor <;> omega
  · simp only; omega
end Gap
