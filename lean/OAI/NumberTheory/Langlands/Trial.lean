module

public import OAI.NumberTheory.Langlands.PPTerm.Term

/-!
# PP trials for windows

A finite positive primitive term evaluated on one window, with input predicates
and markers (e.g. kernels of restrictions to shorter windows). For example,
the preimage on the window of an input predicate restricted to a shorter
window is expressed by joining it with a marker.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u v w
variable {C : Ac.{u}}

/-- PP terms using sorted inputs indexed by `V` and markers indexed by `I`
(each available on every wire). -/
abbrev PPTrial (V : C → Type v) (I : Type w) (X : C) :=
  PPTerm (fun Y => V Y ⊕ I) X

namespace PPTerm

variable {V : C → Type v} {I : Type w} {X Y : C} {S : RawPP C}

/-- Evaluate a trial. -/
def read (t : PPTrial V I X) (y : ∀ {X}, V X → S.pred X) (m : ∀ {X}, I → S.pred X) :
    S.pred X :=
  t.eval (Sum.elim y m)

/-- Trial input. -/
def cut (x : V X) : PPTrial V I X := .var (.inl x)

/-- Trial marker. -/
def mark (i : I) : PPTrial V I X := .var (.inr i)

variable (y : ∀ {X}, V X → S.pred X) (m : ∀ {X}, I → S.pred X)

@[simp] theorem read_cut (x : V X) : (cut x).read y m = y x := rfl

@[simp] theorem read_mark (i : I) : (mark (X := X) i).read y m = m i := rfl

@[simp] theorem read_var (z : V X ⊕ I) :
    read (.var z) y m = Sum.elim y m z := rfl

@[simp] theorem read_top : read (.top (X := X)) y m = ⊤ := rfl

@[simp] theorem read_bot : read (.bot (X := X)) y m = ⊥ := rfl

@[simp] theorem read_sup (s t : PPTrial V I X) :
    (s.sup t).read y m = s.read y m ⊔ t.read y m := rfl

@[simp] theorem read_inf (s t : PPTrial V I X) :
    (s.inf t).read y m = s.read y m ⊓ t.read y m := rfl

@[simp] theorem read_map (f : Mor X Y) (t : PPTrial V I X) :
    (t.map f).read y m = S.map f (t.read y m) := rfl

@[simp] theorem read_pre (f : Mor X Y) (t : PPTrial V I Y) :
    (t.pre f).read y m = S.pre f (t.read y m) := rfl

end PPTerm
end OAI.NumberTheory.Langlands
