module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowAxisUnary
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcTrial
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.TrialBasic

/-!
Couple a tight packet to all far readings simultaneously, using W's
two-axis diagonal length and unary germ formulas.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid]

open _root_.MeasureTheory Berth

noncomputable section

variable (b : Boat T) {X : B.R.N}

private abbrev j := b.atlas.arc true false

private abbrev Marks := {H // H ≤ b.P}

private abbrev cue {X} (i : Pins T X) := if i.1 then b.moving i.2 else b.still i.2

private abbrev earlier (H : b.Marks) : Arc.Earlier H.val.height b.P.height :=
  ⟨H.val.nonneg, H.val.measurable, H.property.2⟩

private abbrev set (t : PPTrial (Pins T) b.Marks X) :=
  t.read b.cue (fun H => b.plaque H.val _)

variable (law : b.atlas.DiagArcLaws true false) (ax : b.atlas.AxisUnary false)
include law

omit [T.Valid] in
private theorem shows : b.j.Shows (kappa T.K) b.width b.P.height (T.diagRead true false) :=
  law.shows (f:=b.P.toProfile) le_rfl

omit [T.Valid] in
private theorem one : b.j.mult = 1 := law.mult.trans b.atlas.mult

include ax

private theorem axis_bar (H) :
    T.axis false (b.bar H) = b.j.kernel b.width H.height :=
  (ax.kernel b.width H.toProfile).trans (law.kernel b.width H.toProfile).symm

private theorem codim {H} (h : H ≤ b.P) : gap ⊤ (b.bar H) = H.mass := by
  have pkt := (b.shows law).packet (b.earlier ⟨H, h⟩)
  erw [← (T.axis false).gap_app, (T.axis false).app_top, b.axis_bar law ax, gap, top_inf_eq]
  rw [pkt.rk_kernel]
  change (T.prod Bool).mass (b.atlas.tapeWire b.width) - _ = _
  rw [pkt.mass, b.one law, one_mul, one_mul, sub_sub_cancel]
  rfl

variable [T.ProductLaws]

private theorem axis_cue (i : Pins T X) :
    T.axis false (b.cue i) = b.j.wCut b.width b.P.height (both T i) := by
  rcases i with ⟨_ | _, p⟩
  · change T.axis false ((roof T).unary.ten.cyl b.wrap p) =
      (b.atlas.arc true false).wCut b.width b.P.toProfile (T.axis false p)
    erw [(T.axis false).app_cyl, law.clear le_rfl (T.axis_const (by decide) p),
      (b.shows law).den_bot rfl, sup_bot_eq]
    rfl
  · exact (ax.jet (f:=b.P.toProfile) le_rfl p).trans (law.axis (f:=b.P.toProfile) le_rfl p).symm


variable [SecondCountableTopology T.K] [RankQuotients.{0}]

private abbrev heard (t : PPTrial (Pins T) b.Marks X) : Fam (G:=(roof T).ground) b.echo X :=
  fun z i => (b.thenAt z i).trial t (aperture T (z / i.jump))
    (fun H => Payload.pulse H.val z i)

private theorem prices {γ} (r : Ringing T γ) (t : PPTrial (Pins T) b.Marks X) :
    Net γ (rk (b.set t)) (fun z i => rk (b.heard t z i)) := by
  obtain ⟨integrable, price⟩ := (b.shows law).trial_full rfl t (both T)
    (fun H => H.val.height) b.earlier
  refine ⟨_, fun z => r z (b.P z) t (fun H => H.val.height z), integrable, ?_⟩
  rw [b.one law, one_mul] at price
  refine Eq.trans ?_ price
  have ep {Y} (H : b.Marks) :
      T.axis false (b.plaque H.val Y) = b.j.den b.width H.val.height Y := by
    erw [plaque, (T.axis false).app_lcyl, b.axis_bar law ax]
    rfl
  refine ((T.axis false).rk_app (b.set t)).symm.trans (congrArg rk ?_)
  exact ((T.axis false).toHom.pull (tRight b.wrap)).app_read_of
    (x:=b.cue) (y:=fun i => b.j.wCut b.width b.P.height (both T i))
    (m:=fun H : b.Marks => b.plaque H.val _) (n:=fun H => b.j.den b.width H.val.height _)
    t (b.axis_cue law ax) ep

theorem linked [(roof T).Day] {γ} (r : Ringing T γ) : Nonempty (b.Link γ) :=
  ⟨{
    rel p q := ∃ t, b.set t = p ∧ b.heard t = q
    net := by rintro _ _ _ ⟨t, rfl, rfl⟩; exact b.prices law ax r t
    top _ := ⟨.top, rfl, rfl⟩
    bot _ := ⟨.bot, rfl, rfl⟩
    inf := by
      rintro _ _ _ _ _ ⟨t, rfl, rfl⟩ ⟨u, rfl, rfl⟩
      exact ⟨t.inf u, rfl, rfl⟩
    sup := by
      rintro _ _ _ _ _ ⟨t, rfl, rfl⟩ ⟨u, rfl, rfl⟩
      exact ⟨t.sup u, rfl, rfl⟩
    map := by rintro _ _ f _ _ ⟨t, rfl, rfl⟩; exact ⟨t.map f, rfl, rfl⟩
    pre := by rintro _ _ f _ _ ⟨t, rfl, rfl⟩; exact ⟨t.pre f, rfl, rfl⟩
    codim := b.codim law ax
    tab h X := ⟨.mark ⟨_, h⟩, rfl, rfl⟩
    stay f := ⟨.cut (false, (roof T).panel f), rfl, rfl⟩
    go {_ _ f} hf := by
      refine ⟨.cut (true, (roof T).panel f), rfl, ?_⟩
      funext z i
      exact congrArg (b.thenAt z i).sp (panel_tr hf _).symm
  }⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
