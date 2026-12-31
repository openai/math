module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark

/-! The opened diadem ignites a spark. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I}

namespace Diadem

variable (D : Diadem g) (h : D.Opens)

theorem rattle_match : (D.rattle h).Match D.A (D.ord g.top) where
  q j := congrArg (fun i : g.Panel => D.stamp.q i.1 i.2) (D.rattle_perm h j)
  n j := congrArg (fun i : g.Panel => D.stamp.N i.1 i.2) (D.rattle_perm h j)
  depth := rfl

theorem rattle_tag (z) (j) :
    (g.scene g.top z).tag ((D.rattle h).perm j) = (g.scene g.base z).tag j :=
  congrArg (fun i : g.Panel => z i.1 i.2) (D.rattle_perm h j)

omit [Fintype I] [DecidableEq I] in
private theorem pick (h : D.Opens) (i) :
    ∃ e, ∀ b : (g.y i).Pivot, D.stamp.Splits i (.inl b.x) (.inl b.y) e := by
  rcases isEmpty_or_nonempty ((g.y i).Pivot) with _ | ⟨⟨b⟩⟩
  · exact ⟨1, isEmptyElim⟩
  obtain ⟨e,s⟩ := D.splits h b
  exact ⟨e, fun c => Subsingleton.elim b c ▸ s⟩

theorem spark : ∃ o : (D.rattle h).Spark D.A, o.Valid := by
  choose n split using D.pick h
  let q (j : g.Panel) := D.stamp.q j.1 j.2
  let N (j : g.Panel) := D.stamp.N j.1 j.2
  let r := D.rattle h
  have left (i) (b : (g.y i).Pivot) :
      D.A.T.q (r.left (D.rattle_some h b)) = D.stamp.q i (.inl b.x) :=
    congrArg q (D.rattle_left h b)
  have right (i) (b : (g.y i).Pivot) :
      D.A.T.q (r.right (D.rattle_some h b)) = D.stamp.q i (.inl b.y) :=
    congrArg q (D.rattle_right h b)
  refine ⟨⟨fun i => n i⟩, fun i _ _ => (n i).2, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i _ e
    obtain ⟨b,rfl⟩ := D.rattle_pivot h e
    obtain ⟨x,y,a,c,d⟩ := split i b
  · rwa [left i b]
  · rwa [right i b]
  · rwa [left i b, right i b]
  · exact fun j hj => c j ((congrArg N (D.rattle_left h b)).symm.trans hj)
  · exact fun j hj => d j ((congrArg N (D.rattle_right h b)).symm.trans hj)

end Diadem
end OAI.NumberTheory.Langlands.LatticeModifications
