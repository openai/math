module

public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.ALab.Flag

/-!
# Grading

Along an ordered product decomposition of the label, in particular along a
short exact sequence (first the quotient, then the kernel). The limit is a
nonexpanding retraction onto the split pairs, like split projection but
asymmetric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- Heat the first part, project and remove the temperature shift
(at a nonnegative time). -/
def gradeAt (x : State G (A.prod B)) (s : ℝ) : State G A × State G B :=
  let p := split (heat (.fst A B) x s)
  (warm p.1 (-s), p.2)

/-- Grade a state (order: first factor, second factor). -/
def grade (x : State G (A.prod B)) : State G A × State G B :=
  limUnder atTop (gradeAt x)

end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.ALab.Flag

open EN

variable {K : LabelKit} {G : Geo K} {A L Q : ALab K}

/-- Quotient part. -/
def piece (f : Flag A L Q) : Piece L.lab Q.lab := ⟨A.lab, f.coord⟩

/-- Quotient grade. -/
def quot (f : Flag A L Q) (x : State G L.lab) : State G Q.lab :=
  (grade (push f.coord x)).1

/-- Kernel grade. -/
def ker (f : Flag A L Q) (x : State G L.lab) : State G A.lab :=
  (grade (push f.coord x)).2

end OAI.NumberTheory.Langlands.ALab.Flag
