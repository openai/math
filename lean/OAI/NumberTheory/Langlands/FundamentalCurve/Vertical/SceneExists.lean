module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.Outfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Alignment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.StageModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenHorizon
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenSeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LinesTransfer
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Lines.LinesNear
import OAI.NumberTheory.Langlands.WireSys.ArithModel.LineResolution.LineValid.LineRegular

/-!
# Opening scenes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable [B.Valid] [T.Valid] [ActiveAPI] [Spectrum T] [LineResolutionAPI]
    {e : T.Active y} [e.Valid]

theorem scene_of (d : e.Diagonal) [d.Good] (L : T.Level) (a : Mode) :
    ∃ S : Scene y L a, S.Fit := by
  obtain ⟨H,h⟩ := LineResolutionAPI.exists_valid (model e L)
    (fun i : Label y L a => witnessLine d i.pat)
  let U := Screen.fromModel y H.toArithModel h.full (frame J L).incl
  have degree : U.Degree := Screen.fromModel_degree _ _ _ _ (fun _ p =>
    (h.realizes.d_eq p).trans (e.d_cut _))
  have see {X} (q : (frame J L).sys.pred X) :
      U.see (H.cut q) = q.val :=
    Screen.fromModel_see ..
  have hs : U.Shows L := by
    intro X p
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨q,rfl⟩ := h.full x
      rw [see]
      exact q.2
    · exact fun hp => ⟨_, see ⟨p,hp⟩⟩
  have hr := regular e L
  have : U.R.Coherent := h.coherent hr
  have : e.R.Coherent := e.regular.coherent
  have g : U.LitBy e H.realize := by
    refine lit hs h.generates d H.realize h.cutExact ?_ h.realize_line
    intro X p
    obtain ⟨q,rfl⟩ := h.full p
    rw [see]
    exact h.realize_cut q
  obtain ⟨s,k⟩ := g.exists_seat
  let S : Scene y L a := ⟨U,H.line,s⟩
  have lines := S.lines d H.realize h.cutExact h.realize_line
  exact ⟨S, {
    shows := hs
    degree := degree
    coherent := h.coherent hr
    dense := h.isDense hr lines.near
    generates := h.generates
    rational := lines.rational
    lines := lines
    horizon := fun _ => Screen.horizon hs degree k
    seat := k
    scales := g.scales_wire k
    lit := ⟨e,d,H.realize, inferInstance, inferInstance, ⟨g,h.realize_line⟩⟩ }⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
