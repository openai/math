module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.View.Regular.ViewOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds

/-!
# Physical goodness for graded transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

namespace View

variable {A : Base}

/-- Valid spindle on the scalar palette. -/
def Good (v : View A) : Prop := v.s.Valid A.pal {⊥} 1

theorem Good.valid {v : View A} (h : v.Good) : v.s.Valid A.pal {⊥} 1 := h

theorem Good.regular {v : View A} (h : v.Good) : v.Regular := h.valid.shaft

theorem good_of_valid {v : View A} {S : Set GField} (h : v.s.Valid A.pal S 1)
    (hb : ⊥ ∈ S) : v.Good := by
  have sub : {⊥} ⊆ S := Set.singleton_subset_iff.mpr hb
  refine
    { pos := h.pos
      shaft := h.shaft
      holds := ?_
      push := fun k e => h.push k (sub e) }
  intro w hw
  have k := h.holds hw
  exact
    { toValid := k.toValid
      increment := k.increment
      active := fun e => k.active (sub e)
      refine := fun e f => k.refine (sub e) (sub f) }

end View

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
