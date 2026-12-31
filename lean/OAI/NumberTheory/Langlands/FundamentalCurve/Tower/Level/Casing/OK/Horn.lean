module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Bobbin.CutWindow
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows

/-!
# Evaluation facts at one width of a widened parade
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable {c : L.Casing l d} {w : ℝ} {f g : Profile q.G} {W : Width d}
variable (h : c.OK)
include h

lemma ready (W) (hf : l.SlotOK 0 f) : (c.F W).Ready (stand q) l f :=
  (h.lift.pennant W).ready hf

lemma ok (hf : l.SlotOK 0 f) :
    (c.F W).label.slots.OK (c.eff w W) f :=
  (stand q).slotOK_ambient _ ((h.ready W hf).ok _)

lemma covers (hw : 0 < c.eff w W) (hf : l.SlotOK 0 f) :
    (stand q).realize.c.Covers
      (B.R.obj.map (c.F.TCmp (stand q) w W))
      (B.R.obj.map (c.F.slotCmp (stand q) w f W))
      (c.bud w f W).oa ((c.F W).label.eval (c.eff w W) f) := by
  have a := h.lift.covers_eval w hf hw
  exact ⟨B.R.obj.map_isIso a.src,B.R.obj.map_isIso a.tgt,a.eq⟩

public lemma epic (hw : 0 < c.eff w W) (hf : l.SlotOK 0 f) (e : f.mass < c.eff w W) :
    (c.horn w f W).Epic := by
  apply Lip.Epic.send
  exact (h.covers hw hf).epic (stand q).faithful
    ((h.ready W hf).ambient.valid.eval_epic (h.ok hf) e)

public lemma has (hw : 0 < c.eff w W) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (e : g ≤ f) :
    (c.horn w f W).Has (c.horn w g W) := by
  apply Lip.Has.send
  use c.F.resH (stand q) w f g W
  have a := h.ready W hf
  exact ((h.covers hw hf).seq
    (a.stage.covers_res ⟨(h.ready W hg).ok _,a.ok _,e⟩)).congr
    (h.covers hw hg) (stand q).faithful
    (a.ambient.valid.eval_res ⟨h.ok hg,h.ok hf,e⟩ hw.le)

public lemma pennantSetup (W) : (c.F W).label.RunSetup (T.motion q) :=
  { (h.valid.obj W).toUnitPhase,h.setup with }

public lemma bobbin [T.Valid] (hw : 0 < c.eff w W) (hf : l.SlotOK 0 f) :
    Bobbin L (c.F W).label (c.eff w W) (c.wire w W) := by
  have n := (h.ready W hf).neutral hw.le
  have s := h.pennantSetup W
  exact ⟨h.le,(isTape_lie _).2 ⟨s.full,_,Valid.level q,T.proj_motion q,s.toPhase⟩,
    s.mult,hw.le,n,Bobbin.asN_eq n⟩

variable [ResolutionAPI false] [LengthComplete B.R.G]

set_option backward.isDefEq.respectTransparency.types false in
public lemma index (hw : 0 < c.eff w W) (hf : l.SlotOK 0 f)
    (b : Bobbin L (c.F W).label (c.eff w W) (c.wire w W)) :
    (c.horn w f W).index = b.cut f := by
  refine ((c.bud w f W).index_incl h.map).trans ?_
  rw [← Lip.teeth_wet]
  have a := h.covers hw hf
  refine Bobbin.teeth (h.ready W hf).ambient (h.ok hf) _ _ _ a.tgt ?_
  let i := (stand q).realize.ciso (c.wire w W)
  change (i.inv ≫ₐ (stand q).realize.c.map _) ≫ₐ _ = _
  rw [Mor.seq_assoc]
  refine (congrArg (i.inv ≫ₐ ·) a.eq).trans ?_
  change i.inv ≫ₐ (i.hom ≫ₐ _) ≫ₐ _ = _
  simp
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK
