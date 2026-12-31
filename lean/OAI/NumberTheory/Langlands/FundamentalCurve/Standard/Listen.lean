module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Refine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Satake
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Rightful
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings.MarkingsDense

/-!
# The measurements on standard stages are intrinsic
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
variable [IsSite D] [IsSite E] (M : Markings D)
  (F : DisplayMap E D) [IsDense F] [HaveComponent k]

open Markings

theorem native_restrict :
    (M.native True).restrict F = Markings.native (fun i => (M i).restrict F) True := by
  let N : Markings E := fun i => (M i).restrict F
  have sel : Selects N M F := .ofEquiv (.refl _) fun _ => rfl
  refine Deco.Family.same_dec fun X => Deco.Hom.antisymm (sel.mapping id X)
    { denom := ?_, trust := ?_, unitBills := id }
  · have om {V} (h : Omission N V) : ∃ U, Omission M U ∧ U.restrict F = V := by
      induction h with
      | top => exact ⟨_,.top,rfl⟩
      | one i => exact ⟨_,.one i,rfl⟩
      | inf _ _ u v =>
        obtain ⟨_,a,rfl⟩ := u
        obtain ⟨_,b,rfl⟩ := v
        exact ⟨_,.inf a b,rfl⟩
    rintro _ ⟨V,l,e⟩
    obtain ⟨_,a,rfl⟩ := om l
    exact ⟨_,a,e⟩
  · rintro R g m h
    rw [Category.id_comp] at h
    apply TrustedBy.mono h
    rintro _ ⟨s,rfl⟩
    obtain ⟨r,e⟩ := extend_root F s
    exact ⟨r,e X⟩

end
theorem computes_of_shift {S : Deck D Time} {U : Deco.Family D} {W : FrameLaw S.quot ι}
    {B : FrameLaw D ι} {r : Time → Module.End ℂ (Lines U B)}
    (forget : W.pull S.incl = B)
    (act : ∀ t X x, ∃ h : (U.dec ((S.move t).obj X)).Hom (U.dec X) (𝟙 _),
      look X (r t x) = warp h (dropGL (W.trans (S.shift t X))) (look _ x)) :
    Computes S U W B r := by
  subst B
  refine ⟨rfl,?_⟩
  intro t X Y f hf x
  obtain ⟨g,rfl⟩ := S.factor t f hf
  rw [baseMap_comp, S.base_shift,DisplayMap.base_map,unop_comp,unop_id]
  obtain ⟨h,e⟩ := act t X x
  rw [e, ← warp_look x g]
  exact ⟨(U.hom g).comp h, warp.comp _ _ _ rfl (fun p => by
    have e := congrArg Units.val (W.trans_comp (S.shift t X) (S.incl.map g) p).symm
    rw [locMap,S.base_shift] at e
    exact e) _⟩
end Monitor

namespace Canvas

open Monitor Songbook

variable {C : Canvas k} {i : Timed} (U : C.Scorebook) (L : C.Card)

abbrev mechanism (C : Canvas k) (i) :=
  C.span.deck (Shape.flow.time i)

/-- The linearized associated bundle. -/
abbrev linearized (ρ : C.Metered i ι) : FrameLaw (C.mechanism i).quot ι :=
  ((Card.onTime L).T i).push ρ
theorem computes_timed (ρ : C.Metered i ι) :
    Computes (C.mechanism i) (node U i) (linearized L ρ)
      ((L.label.T i).push (forgetTime ρ)) (fun t => timed ρ t U L) :=
  computes_of_shift (law_ext fun f => ContinuousMap.ext fun p => congrArg ρ
    (L.label.flowLabel_incl _ (Card.stable L) f p))
    (fun t X x => ⟨_,look_timed ρ t x X⟩)

variable {A : OpenSubgroup C.K} [Fintype (Leaves A)] [DecidableEq (Leaves A)]

theorem sample_timed {a : C.Here A i} (V : TimedVerse a ι) :
    Sample (C.mechanism i) (node U i) (linearized L V.flat)
      (Strong U L V) (measurement U L V) :=
  (computes_timed U L (i := i) V.flat).sample

theorem sample_native (h : Rightful C.span U) (S : Cof) (e)
    {a : C.Here A ⟨right S⟩} (V : TimedVerse a ι) :
    Sample (C.mechanism ⟨right S⟩) ((rightMarks C.span S e).native True)
      (linearized L V.flat) (Strong U L V) (measurement U L V) := by
  rw [← h.native]
  exact sample_timed U L V

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
