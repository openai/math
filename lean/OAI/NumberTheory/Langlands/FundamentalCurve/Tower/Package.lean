module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fabric
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixRoom
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Readouts

/-!
# Packing properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

open Wires.Frame (Compatible)

omit [B.R.NeutralTensor] in
private theorem enlarge {M : Type} {m : M → Model B.k B.pool} {D : Stage m}
    {ok ok'} (h : D.Merges ok) (i : ∀ f, ok f → ok' f) : D.Merges ok' where
  pack I J a b c := by
    obtain ⟨f,l,g,v⟩ := h.pack I J a b c
    exact ⟨f,l,i _ g,v⟩
  return_ A I J a b c := by
    obtain ⟨f,l,g,v⟩ := h.return_ A I J a b c
    exact ⟨f,l,i _ g,v⟩

variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores] (S : Retained)

theorem mid_pure :
    T.high.frame.Pure (T.mid.stage S) 1
      (accept T.high.wires T.high.circles S False) :=
  SpanData.pureBg T.high.frame_good _

section
variable [T.high.Supply]

theorem mid_merges :
    (T.mid.stage S).Merges
      (fun f => T.high.frame.Clean f.row (f.atModel 1)) := by
  refine enlarge (T.high.merges_reader _ _
    (SpanData.readerAmplifies T.high.frame_good _)) ?_
  rintro f ⟨h,c,r⟩
  have e : (h : B.model.R → B.model.R) = f.atModel 1 :=
    funext fun x => r 1 (f := fun _ => x) (fun _ => rfl) 0
  exact e ▸ c

theorem mid_matrix : (T.mid.stage S).MatrixRoom :=
  (SpanData.readerHasClear T.high.frame_good _).matrixRoom
    T.high.frame_good.toSound (T.mid_merges S)

end

variable [T.ApertureRules] [T.Sized] [T.Fabric]

theorem right_pure :
    T.low.frame.Pure (T.right.stage S) (.gen 0)
      (accept T.low.wires T.low.circles S True) :=
  StageData.pureBg Fabric.good T.low.frame_good _

variable [T.low.Supply]

theorem right_merges :
    (T.right.stage S).Merges
      (fun f => T.low.frame.Clean f.row (f.atModel (.gen 0))) := by
  refine enlarge (T.low.merges_reader _ _
    (StageData.readerAmplifies Fabric.good T.low.frame_good _)) ?_
  rintro f ⟨h,c,r⟩
  have e : (h : B.model.R → B.model.R) = f.atModel (.gen 0) :=
    funext fun x => r (.gen 0) (f := fun _ => x) (fun _ => rfl) 0
  exact e ▸ c

theorem right_matrix : (T.right.stage S).MatrixRoom :=
  (StageData.readerHasClear Fabric.good T.low.frame_good _).matrixRoom
    T.low.frame_good.toSound (T.right_merges S)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
