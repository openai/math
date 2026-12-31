module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Listen

/-!
# Tuning the recipe to a complete curve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via _root_.Filter Topology Shape
variable {k : Type} [Field k] [Points k]
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
variable {D E : Display k}

namespace Monitor

section
omit [Points k]

variable (S : Deck D Time)

def Stands (U : D.Patch) : Prop :=
  ∀ t, U.restrict (S.move t) = U

def Signal (p : Nat.Primes) (U : D.Patch) : Prop :=
  (U ≠ ⊤ ∧ Stands S U ∧ ∀ V, V ≠ ⊤ → Stands S V → U ≤ V → V ≤ U) ∧
  ∃ V, U ≤ V ∧ IsCoatom V ∧
    ∀ t, V.restrict (S.move t) = V ↔
      t.toAdd ∈ AddSubgroup.zmultiples (Real.log p.val)

theorem signal_standard (C : Canvas k) (d : Deletion C.span) (p U) :
    Signal (C.mechanism whole) p U ↔ U = beacon C.span p :=
  Beacon.eq_iff d p U

variable {S} {T : Deck E Time} (q : Deck.Ladder T S (.id _))

theorem restrict_move (U : D.Patch) (t : Time) :
    (U.restrict q.top).restrict (T.move t) = (U.restrict (S.move t)).restrict q.top := by
  refine Display.Patch.ext fun X => ?_
  let f := q.arr (T.shift t X)
  obtain ⟨g,e⟩ := S.factor t f ((q.tag _).trans (T.tag_shift _ _))
  have h := q.base (T.shift t X)
  unfold f at e
  erw [e,baseMap_comp,S.base_shift,DisplayMap.base_map,T.base_shift,Category.id_comp] at h
  have eq := U.map g
  rw [h] at eq
  exact eq
/-- The index criterion transfers along the order isomorphism of patches. -/
theorem signal_pass (e : D.Patch ≃o E.Patch) (he : ∀ U, U.restrict q.top = e U) (p U) :
    Signal T p (U.restrict q.top) ↔ Signal S p U := by
  have h V t : (e V).restrict (T.move t) = e (V.restrict (S.move t)) := by
    rw [← he, restrict_move, he]
  rw [he]
  unfold Signal Stands
  rw [e.surjective.forall,e.surjective.exists]
  simp_rw [← e.map_top, h, Ne, e.injective.eq_iff, e.le_iff_le, e.isCoatom_iff]

end

variable {T : Deck E Time}

/-- Illustrated use with standard stages and equivariant refinements. -/
theorem hear_densely (C : Canvas k) {U} (h : Rightful C.span U) (L : C.Card)
    (I : Cof) (e)
    [IsSite (C.span.obj ⟨right I⟩)] [IsSite E]
    (q : Deck.Ladder T (C.mechanism ⟨right I⟩) (.id _)) [IsDense q.top]
    [HaveComponent k] [HaveOmega k]
    {A : OpenSubgroup C.K} [Fintype (Leaves A)] [DecidableEq (Leaves A)]
    {a : C.Here A ⟨right I⟩} (V : Canvas.TimedVerse a ι) :
    Sample T (Markings.native (fun i => (rightMarks C.span I e i).restrict q.top) True)
      ((Canvas.linearized L V.flat).pull q.bottom)
      (Canvas.Strong U L V) (Canvas.measurement U L V) := by
  rw [← native_restrict]
  exact (Canvas.sample_native U L h I e V).restrict q ((h.principal _ _).exact True)

end Monitor
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
