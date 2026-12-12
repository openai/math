module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.FieldDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Witness
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Concrete
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs

/-!
# Paper 1, ex:logs and the pure-field variant from §K

The dual relative H^1 system in specified bases is `system logs23`.
We assert the shape as a **system** (both period matrix and Deligne
Hodge torus matrices), the computation of the Mumford–Tate group
and its dimension, description as extension in the Hodge category,
filtration formulas, and algebraic independence of the three
displayed entries over qbar.

We also include the conclusions from §K. Here pureField is represented
via the `purePart` category as in our formalization of the K theorems;
in particular it includes all periods of smooth projective varieties
over number fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Cell AlgebraicGeometry Groups Matrix

structure LogExample : Prop where
  geometry : Geometry23
  realization :
    ∃ r : (cell marks23).Frames (algebraMap ℚ ℂ) 1 (Option (Fin 2)),
      choice23.Witness r ∧
      r.hsys.dual = system logs23 ∧
      glDual r.period = element tatePeriodUnit logs23
  dlog_generator : Gm.dlogD ℚ ≠ 0 ∧ Submodule.span ℚ {Gm.dlogD ℚ} = ⊤
  relative_F_one : (cell marks23).FD 1 1 = Submodule.span ℚ {dlogRel marks23}
  geometric : HGeometric (system logs23)
  extension : ExtensionShape (system logs23)
  associated_grade : (system logs23).IsGrade id (graded (Fin 2))
  mt : (system logs23).mt id = group (Fin 2)
  dim_mt : zdim ((system logs23).mt id : Set (GL (Option (Fin 2)) ℂ)) = 3
  independent : AlgebraicIndependent qbar (row logs23)
  fields : FieldResult (HGeometric.purePart id) logs23

end OAI.NumberTheory.Transcendence.MumfordTate.Example
