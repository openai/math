module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Monitor.Signal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ViewGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Polarity

/-!
# Some side conditions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard
open Sites Forms Shape
variable {k : Type} [Field k]
namespace Monitor

variable {D E : Display k} {S : Deck D Time} {T : Deck E Time}

theorem signal_dense (q : Deck.Ladder T S (.id _)) [IsSite D] [IsSite E] [IsDense q.top] :
    ∃ e : D.Patch ≃o E.Patch, (∀ U, U.restrict q.top = e U) ∧
      ∀ p U, Signal T p (U.restrict q.top) ↔ Signal S p U :=
  let e := Display.Patch.viewIso q.top.view
  ⟨e, fun _ => rfl, signal_pass q e (fun _ => rfl)⟩

end Monitor

namespace Canvas

theorem isSite_span (C : Canvas k) (i) : IsSite (C.span.obj i) := by infer_instance

variable {C : Canvas k} [GalCompact C.K] {F : Type} [Field F] [NumberField F]
    {ι : ClosureHom ℚ F} {S : Cof} (v : FinPlace F)

theorem Census.canChoose (c : C.Census) (a : C.Has (KF C.K ι) (right S)) :
    ∃ T, ∃ (_ : T.val ⊆ S.val) (b : C.Has (KF C.K ι) (right T)),
      Nonempty (PolarCard b (Reading.sign v)) :=
  c.polarCard a _ fun x => by
    rcases (Reading.isSign_sign v).values x with h|h <;> rw [h] <;> norm_num

theorem PolarCard.signs {a : C.Has (KF C.K ι) (right S)}
    (r : PolarCard a (Reading.sign v)) :
    SignLine r.timed (pointSign v) := r.signLine

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
theorem finiteLeaves {k : Type} [Field k] (C : Canvas k) (A : OpenSubgroup C.K) :
    Finite (Leaves A) := by infer_instance
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites Forms CategoryTheory
variable {k : Type} [Field k]

theorem sheet_prest (C : Canvas k) (i) : IsPrest (C.sheet.obj i) := by infer_instance
theorem span_prest (C : Canvas k) (i) : IsPrest (C.span.obj i) := by infer_instance

variable {D E : Display k} {U : Deco.Family D} (h : U.Exact)
include h
theorem also_exact (F : DisplayMap E D) : (U.restrict F).Exact := by
  intro X Y u
  have a := h (F.map u)
  rw [F.base_map] at a
  exact a

theorem omega_sheaf [IsSite D] [Points k] [HaveOmega k] :
    Presheaf.IsSheaf D.J U.O :=
  have := h.isSiteMap
  Deco.Family.isSheaf_O

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
