module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageBooking
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Rain
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps

/-!
# Sales via awards
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

attribute [local instance low] InnerProductSpace.complexToReal

variable {L M : T.Level}

variable [Division.Laws] [PencilExtension.{0}] [L.Outlook]
variable {d : Type} [Fintype d]

lemma defect_wet [B.R.Coherent] (h : M ≤ L)
    {G : Diagram d L.H.B} {N : Diagram d B.R.B}
    (ha : L.hScalar.Horizontal G) (hb : B.heightScalar.Horizontal N)
    (i : (L.realDiagram G).IsoOn N Set.univ)
    (x : d → GaussRat) (u : M.harmonic) :
    L.rowDefect G x (L.seat (hoist h u)) = M.reliance N x u := by
  have k := Outlook.realize ha
  have a := Outlook.ambient_valid L
  have e : B.heightScalar.vec (L.realDiagram G) (nc x) = B.heightScalar.vec N (nc x) := by
    simpa using k.vec_compare a hb i.compare (nc x)
  have e' : gram (L.realDiagram G) (nc x) (nc x) = gram N (nc x) (nc x) := by
    simpa using k.gram_compare a hb i.compare (nc x) (nc x)
  dsimp only [rowDefect,reliance]
  rw [← Outlook.gram_realize ha,e',e]
  rfl

variable [SecondCountableTopology T.K]
variable [Arith.ResolutionAPI false] [Arith.BasedUniqueAPI] [LevelSourceAPI] [T.Marshal] [VH]
variable [L.BoxOffice]

lemma festival (s : L.Studio l) {f g : Profile q.G} {τ : (lie q).Loom} {δ ε : ℝ}
    (aw : Award l f g τ δ) (de : δ ≤ ε)
    {S F U} (k : s.Wager f g S F U) {p} (ticket : s.Pass f g p ε)
    (z : L.Z) (t : L.Loom)
    (slip : ∀ x ∈ ({1,z} : Set _), √x.scale * (δ + dist (upLoom s.le τ) t) ≤ ε) :
    L.Fest L.seat S (F.pull (projOfLE s.le)) (U.pull (projOfLE s.le))
      (L.note p g.mass) (L.note p ε) z t ε := by
  let := s.setup.arith
  obtain ⟨d,e,ι,_,_,_,u,v,x,y,H,G,hH,pos,hg,r,wet,raw⟩ := aw
  obtain ⟨c,h,rfl⟩ := (BoxOffice.opens s).fit H hH
  have vld := Outlook.ambient_valid L
  have sim := WireSys.Sub.based_similarity vld c.map
  have real := (lie q).D.sub.realize_similarity vld false
  have hn := real.horiz hg
  have iso := h.wet Set.univ G
  let w := f.mass + g.mass
  refine ⟨d,e,ι,_,_,_,hoist s.le ∘ u,hoist s.le ∘ v,x,y,c.libretto w f g,
    _,_,G.post c.map.bundleAF,ticket k h pos,sim.horiz hg,(sim.rank _).trans r,
    h.budget x y hn ((real.rank _).trans r) k.slot k.cap k.pos rfl (sim.horiz hg) iso ?_,
    ?_⟩
  · intro m hm
    refine (wet _ (k.sep m hm)).trans ?_
    have ms : 0 < m.scale+1 := add_pos m.scale_pos one_pos
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right de ms.le) k.pos.le
  · apply clean_hoist s.le _ slip
    have ha := (h.reads k.slot.ok k.cap.ok k.pos (show w = _ from rfl)).slot
    have hb := h.facts.horizontal w k.slot.ok k.pos
    simp only [Function.comp_apply]
    have hg' : L.hScalar.Horizontal (G.post c.map.bundleAF) := sim.horiz hg
    simp_rw [defect_wet s.le ha hb (h.wetSlot k.slot.ok),defect_wet s.le hg' hn iso]
    exact raw

variable [Awards T]

public theorem booking : L.Booking where
  sells s := by
    intro u tip p hp g hg τ pay δ ε hd de
    filter_upwards [Awards.earn s.setup tip hg pay hd,
      (BoxOffice.opens s).pass tip g p hp ε (hd.trans_le de)] with n aw ticket
    exact fun k => festival s aw de k ticket

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
