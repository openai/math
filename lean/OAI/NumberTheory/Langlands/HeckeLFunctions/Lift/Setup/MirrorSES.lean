module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Reflect
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

/-!
# Presentation invariance of the SES, entrywise

Evidence for "canonical" in the unary pairing theorem. On a common
dense display, decorated inputs which match (and comparable order
data) give matching subobject conditions even on sections. This
is phrased directly in terms of the condition on the middle term
as a subobject of the presenting presheaf ("Lifted"); image
and kernel after sheafification are then determined too.

Use with the comparison of unary geometric data when asserting
presentation independence. For actual recovery of the metric/degree
scale we directly prove transport of the intrinsic test on global
sections; see also `CaliperCompare`.
-/

public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k] [HaveOmega k]
  {C D E : Display k} [IsSite C] [IsSite D] [IsSite E]
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  {U : Setup D P} [U.Good] (F : DisplayMap C D) [IsDense F] {X : C.Test}

theorem lifted_dense {t p d} :
    (U.restrict F).ext.Lifted (Y := X) t p d ↔ U.ext.Lifted (Y := F.obj X) t p d := by
  refine ⟨reflect_lifted (U.ord.reflects_dense F), fun h => ?_⟩
  have k := (U.compare_restrict F).cmp.lifted (Y := X) h
  change (U.restrict F).ext.Lifted
    ((U.dec (F.obj X)).hom_id.tmap t) p ((U.dec (F.obj X)).hom_id.dmap d) at k
  rw [Deco.tmap_id, Deco.dmap_id] at k
  exact k

variable {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
  {V : Setup E Q} [V.Good] (G : DisplayMap C E) [IsDense G]

/-- Common-span version. If the restricted decorations agree then the
identity decoration homomorphisms give `m` (by rewriting); in this case
the t/d maps below are just the identifications, so one can try both
directions with mutually inverse profile maps. -/
theorem lifted_across
    (m : (U.family.restrict F).Mapping (V.family.restrict G) (.id C))
    {φ : P →ₗ[ℝ] Q}
    (c : (U.ord.restrict F).Comparable (V.ord.restrict G) (.id C) φ)
    {t p d} (h : U.ext.Lifted (Y := F.obj X) t p d) :
    V.ext.Lifted (Y := G.obj X) ((m X).tmap t) (φ p) ((m X).dmap d) :=
  have cmp : (U.restrict F).Compare (V.restrict G) (.id C) φ := ⟨m,c⟩
  (lifted_dense G).mp (cmp.cmp.lifted (Y := X) ((lifted_dense F).mpr h))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
