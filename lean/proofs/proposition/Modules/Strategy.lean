import Rules
import Coordinates
namespace Gap
open SplythoffSteps

def Mark (x y : ℕ) : Prop :=
  (x=0 ∧ y=0) ∨ ∃ i, (x=X i ∧ y=Y i) ∨ (y=X i ∧ x=Y i)

theorem flipMark {x y : ℕ} (h : Mark x y) : Mark y x := by
  rcases h with ⟨a,b⟩|⟨i,e⟩
  · exact Or.inl ⟨b,a⟩
  exact Or.inr ⟨i,Or.symm e⟩

theorem good (i : ℕ) : Mark (X i) (Y i) := Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩

theorem noPair (i j : ℕ) (m : move 5 (X i,Y i) (X j,Y j)) : False := by
  have f := down m
  have l : j < i := by
    by_contra! h
    have := mx h
    have := md (show i+1 ≤ j+1 by omega)
    unfold Y at f
    omega
  have a := sx l
  have b := sy l
  have c := gapD i
  have d := gapD j
  have e := sd (show j+1 < i+1 by omega)
  have g := data.free i j l
  apply disjoint _ _ (by omega) (apart i j) (apart j i).symm (by omega) _ _ m
  all_goals unfold Y; omega

theorem noMove {x y u v : ℕ} (p : Mark x y) (q : Mark u v)
    (m : move 5 (x,y) (u,v)) : False := by
  have z : ∀ i, ¬ move 5 (X i,Y i) (0,0) := by
    intro i h
    have := gapD i
    have := posX i
    apply disjoint _ (le_refl 0) _ _ _ _ _ _ h
    all_goals try unfold Y
    all_goals omega
  have w : ∀ i, ¬ move 5 (X i,Y i) (u,v) := by
    intro i h
    rcases q with ⟨rfl,rfl⟩|⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact z i h
    · exact noPair i j h
    exact noPair i j (Or.symm h)
  rcases p with ⟨rfl,rfl⟩|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · have := down m; omega
  · exact w i m
  exact w i (flipM m)

theorem hitX (i y : ℕ) (l : X i ≤ y) (e : ¬ Mark (X i) y) :
    ∃ u v, Mark u v ∧ move 5 (X i,y) (u,v) := by
  have pos := posX i
  by_cases b : Y i < y
  · exact ⟨X i,Y i,good i,Or.inl (Or.inr (Or.inl ⟨rfl,b⟩))⟩
  have n : y ≠ Y i := by intro h; subst y; exact e (good i)
  unfold Y at b n
  by_cases a : y < X i + 5
  · refine ⟨0,0,Or.inl ⟨rfl,rfl⟩,Or.inl (Or.inr (Or.inr ?_))⟩
    exact ⟨X i,y,pos,by omega,le_rfl,le_rfl,by rw [abs_lt]; constructor <;> omega,
      Or.inl (by simp)⟩
  rcases lower i (y-X i) (by omega) (by omega) with ⟨j,h,d,g⟩|⟨j,_,p,q,r⟩
  · have := sx h
    refine ⟨X j,Y j,good j,Or.inl (Or.inr (Or.inr ?_))⟩
    unfold Y
    refine ⟨X i-X j,y-(X j+D (j+1)),by omega,by omega,by simp,by simp,?_,Or.inl ?_⟩
    · rw [abs_lt]; constructor <;> omega
    simp only [Prod.mk.injEq]; constructor <;> omega
  unfold S at p q r
  have := posX j
  exact ⟨X j,Y j,good j,land this (by unfold Y; omega) (by omega) (by omega) (by omega) pos⟩

theorem sortedHit (x y : ℕ) (l : x ≤ y) (e : ¬ Mark x y) :
    ∃ u v, Mark u v ∧ move 5 (x,y) (u,v) := by
  by_cases z : x=0
  · subst x
    have : 0 < y := by by_contra! h; exact e (Or.inl ⟨rfl,by omega⟩)
    exact ⟨0,0,Or.inl ⟨rfl,rfl⟩,Or.inl (Or.inr (Or.inl ⟨rfl,this⟩))⟩
  rcases cover x (by omega) with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact hitX i y l e
  have := gapD i
  exact ⟨X i,Y i,good i,Or.inr (Or.inr (Or.inl ⟨rfl,by unfold Y at l; omega⟩))⟩

theorem hit (x y : ℕ) (e : ¬ Mark x y) :
    ∃ u v, Mark u v ∧ move 5 (x,y) (u,v) := by
  rcases le_total x y with l|l
  · exact sortedHit x y l e
  obtain ⟨u,v,p,q⟩ := sortedHit y x l (fun h => e (flipMark h))
  exact ⟨u,v,p,flipM q⟩
end Gap
