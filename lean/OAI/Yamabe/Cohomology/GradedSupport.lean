module

public import OAI.Yamabe.Cohomology.Cosheaf
public import OAI.Yamabe.Cohomology.CochainComplex

namespace OAI

/-!
# Subcomplexes organized by open sets
-/

open TopologicalSpace

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf

variable {X : Type*} [TopologicalSpace X] {E : RationalComplex}

/-- Stability of a spread under the operators of the complex. -/
public structure Graded (s : SupportCosheaf X E) : Prop where
  d {U} {a} : a ∈ s.subspace U → E.d a ∈ s.subspace U
  p (n) {U} {a} : a ∈ s.subspace U → E.p n a ∈ s.subspace U

variable {s : SupportCosheaf X E} (hs : s.Graded)

/-- The subcomplex of cochains in the spread for `U`. -/
@[expose] public def Graded.sub (U : Opens X) : RationalComplex where
  carrier := s.subspace U
  d := E.d.restrict (fun _ => hs.d)
  p n := (E.p n).restrict (fun _ => hs.p n)
  project_comp m n x := Subtype.ext (by
    split_ifs with h
    · subst h; exact E.pp_eq _ _
    · exact (E.project_comp m n x).trans (ite_eq_right h))
  d_comp_d x := Subtype.ext (E.d_comp_d _)
  d_project n x := Subtype.ext (E.d_project n _)

end Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf

end

end OAI
