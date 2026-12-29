import Strategy
namespace Gap
open SplythoffSteps

theorem loseMark (x y : ℕ) (p : Mark x y) : losing 5 (x,y) := by
  apply (game _).mpr
  rintro ⟨u,v⟩ m h
  obtain ⟨a,b,q,n⟩ := hit u v (fun g => noMove p g m)
  have l := down m
  have r := down n
  exact (game _).mp h _ n (loseMark a b q)
termination_by x+y
decreasing_by omega

theorem entry (i : ℕ) : inTable 5 (X i,Y i) :=
  ⟨posX i,Nat.le_add_right _ _,loseMark _ _ (good i)⟩

theorem adj (i : ℕ) : consecutive 5 (X i,Y i) (X (i+1),Y (i+1)) := by
  refine ⟨entry i,entry (i+1),(span i).1,?_⟩
  rintro ⟨⟨u,v⟩,⟨p,l,h⟩,a,b⟩
  change 0 < u at p
  change u ≤ v at l
  change X i < u at a
  change u < X (i+1) at b
  have m : Mark u v := by
    by_contra z
    obtain ⟨c,d,g,n⟩ := hit u v z
    exact (game _).mp h _ n (loseMark c d g)
  rcases m with ⟨f,_⟩|⟨j,⟨f,_⟩|⟨f,g⟩⟩
  · omega
  · by_cases e : j ≤ i
    · have := mx e; omega
    have := mx (show i+1 ≤ j by omega)
    omega
  have := gapD j
  unfold Y at g
  omega

theorem impossible (h : Set.Finite {d : ℤ × ℤ | ∃ p q : ℕ × ℕ,
    consecutive 5 p q ∧ d = step p q}) : False := by
  obtain ⟨B,hB⟩ := (h.image (fun z => z.2 - z.1)).bddAbove
  obtain ⟨i,l⟩ := jumps B.toNat
  have m : step (X i,Y i) (X (i+1),Y (i+1)) ∈ {d : ℤ × ℤ | ∃ p q : ℕ × ℕ,
      consecutive 5 p q ∧ d = step p q} := ⟨_,_,adj i,rfl⟩
  have z := hB (Set.mem_image_of_mem (fun z : ℤ × ℤ => z.2 - z.1) m)
  simp only [step,Y,Nat.cast_add] at z
  change ((X (i+1) : ℤ) + D (i+2) - ((X i : ℤ) + D (i+1))) -
      ((X (i+1) : ℤ) - X i) ≤ B at z
  omega
end Gap
