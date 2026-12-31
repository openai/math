module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.MoveConstruction
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.LiftBroad
import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Restricted
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Putting together stage, lift, and translation for slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- Base change formalities used here. -/
class BasedFibers : Prop where
  fiber_sub {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {G : AF C S.B}
      (m : BasedAddMap F G) {X} (U : Sb (F.bundle X).obj) :
    (G.bundle X).fiber (m.sub U) = m.cut ((F.bundle X).fiber U)
  sub_sat {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {G : AF C S.B}
      (m : BasedAddMap F G) {X} {p : (F.bundle X).Cut} :
    (F.bundle X).Rational p → m.sub ((F.bundle X).sat p) = (G.bundle X).sat (m.cut p)



section
variable {R : Arith} [R.NeutralTensor] {W : WireClass R}

namespace HStage

theorem cut_injective (S : HStage R W) {X} :
    Function.Injective (S.realize.cut (X := X)) :=
  fun _ _ e => S.realize.emb.injective e

theorem rational_iff (S : HStage R W) (v : S.realize.CutExact) {X} (p : (S.F.bundle X).Cut) :
    (W.ofN X).Rational (S.realize.cut p) ↔ (S.F.bundle X).Rational p := by
  have e : (W.ofN X).d (S.realize.cut p) = (S.F.bundle X).d p := S.realize.d_cut v p
  rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot,e]
end HStage
end

section
variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

open Jet
namespace HStage

def evalFiber (S : HStage R W) (l : t.Label G) (w : ℝ) (f : Profile G) (n : W.OK (t.T w)) :
    (S.F.bundle n.inN).Cut :=
  (S.F.bundle n.inN).fiber (S.eval l w f n).ker

variable {w : ℝ} {f : Profile G}

theorem evalFiber_rat (n : W.OK (t.T w)) :
    (S.F.bundle n.inN).Rational (S.evalFiber l w f n) :=
  Bundle.rational_fiber ..

theorem sat_evalFiber (n : W.OK (t.T w)) :
    (S.F.bundle n.inN).sat (S.evalFiber l w f n) = (S.eval l w f n).ker := by
  rw [evalFiber, (S.F.bundle n.inN).fiber_ker ((S.slots l).slot w f)]
  exact Bundle.sat_ker ..

variable [BasedFibers]

theorem HasSlots.realize_evalFiber (h : S.HasSlots l) (ha : l.HasSlots)
    (k : PacketLaws l) (hf : S.SlotOK l w f) (hw : 0 ≤ w) (n : W.OK (t.T w)) :
    S.realize.cut (S.evalFiber l w f n) = l.kernel w f := by
  rw [evalFiber, ← BasedFibers.fiber_sub, S.realize.kernel_image (h.covers_eval hf hw n)]
  change (t.T w).fiber (l.eval w f).ker = _
  rw [ha.valid.eval_ker hf.toSlotOK hw]
  exact (k.rational (P₀ := .tape) hw hf.regular).fiber_sat

theorem hasSlots (S : HStage R W) (v : S.realize.CutExact) (ha : l.HasSlots)
    (k : PacketLaws l) (ht : W.HasTape t) : S.HasSlots l := by
  refine liftSlots ha ht ?_ ?_
  · intro w _ hw n
    have e : l.kernel w 0 = ⊤ := k.zero (P₀ := .tape) ((Profile.mass_nonneg _).trans hw.le)
    exact ⟨⊤, (S.realize.emb.app_top (X := n.inN)).trans e.symm⟩
  · intro w f hf bw n
    have hw := f.mass_nonneg.trans bw.le
    obtain ⟨p,hp⟩ := hf.scope w hf.toSlotOK bw n
    have r : (S.F.bundle n.inN).Rational p := (S.rational_iff v p).mp (by
      erw [hp]; exact k.rational (P₀ := .tape) hw hf.regular)
    refine ⟨_, Bundle.bundle_sat_quot _ p,?_⟩
    rw [BasedFibers.sub_sat _ r,hp,ha.valid.eval_ker hf.toSlotOK hw]
    rfl

/-- A generic predicate criterion for a move, using only broad widths. -/
theorem MoveContext.moves (c : S.MoveContext T l) (k : PacketLaws l)
    {m : BasedTMap S.F T.F} {g : Profile G}
    (h : ∀ w, S.SlotOK l w f → T.SlotOK l w g → f.mass < w → g.mass < w →
      ∀ (n : W.OK (t.T w)) (p : (S.F.bundle n.inN).Cut),
      S.realize.cut p = l.kernel w f → T.realize.cut (m.cut p) = l.kernel w g) :
    S.Moves T l m f g := by
  refine KernelMove.moves ?_ c
  intro w hf hg x y n
  rw [← sat_evalFiber,← sat_evalFiber, BasedFibers.sub_sat _ (evalFiber_rat _)]
  refine congrArg _ (T.cut_injective ?_)
  have hw := f.mass_nonneg.trans x.le
  exact (h w hf hg x y n _ (c.src.realize_evalFiber c.amb k hf hw n)).trans
    (c.tgt.realize_evalFiber c.amb k hg hw n).symm

end HStage
end

/-- Assembly at a slot setup assuming ambient slots and profile stability. -/
theorem SlotSetup.slotTheory [BasedFibers] [KernelAPI] [OptimizationAPI]
    [Resolutions] [RegularResolutionAPI] [BasedLifts]
    {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G} (h : SlotSetup l s)
    {W : WireClass R} (ht : W.HasTape t) (k : Jet.PacketLaws l) (ha : l.HasSlots)
    (right : ∀ {w f}, l.SlotOK w f → ∀ z, l.SlotOK w (f.right z)) :
    SlotTheory W l s := by
  have opt := h.good.optimizerLaws
  have laws := h.good.sectionLaws
  have sub {c : Bool} (hc : c = true → R.FormComplete)
      {U : R.wires.Sub} (v : (W.stage U c).Valid c) (le : U ≤ s.D.sub) :
      (W.stage U c).Horizontal s c :=
    ⟨v, fun _ p => (opt.D_mem _).mp (le (W.mem_realize (W.horiz_valid U c hc) p))⟩
  have horiz (c : Bool) (hc : c = true → R.FormComplete) :
      (W.stage s.D.sub c).Horizontal s c :=
    sub hc (W.stage_of_good (W.horiz_good opt.D_regular c hc)) le_rfl
  refine ⟨ha,fun v => HStage.hasSlots _ v ha k ht,
    fun hs ht' e => e.moves ⟨hs,ht',ha,ht⟩,?_,sub,horiz,?_,right,?_⟩
  · exact fun hs ht' e f => HStage.MoveContext.moves ⟨hs,ht',ha,ht⟩ k
      (fun _ _ _ _ _ _ p hp => (e p).trans hp)
  · intro c hc f w hf x n
    apply (W.hasCut_iff (W.horiz_valid s.D.sub c hc)).mpr
    apply (opt.D_mem _).mpr
    exact laws.core_ker (f.mass_nonneg.trans x.le) f
  · intro c hc z f
    have hs := HStage.hasSlots _ (horiz c hc).cutExact ha k ht
    refine HStage.MoveContext.moves ⟨hs,hs,ha,ht⟩ k ?_
    intro w _ _ x _ n p hp
    erw [W.translate_realize (W.horiz_valid s.D.sub c hc) opt.D_scales, opt.D_eval, hp]
    exact laws.act_ker (f.mass_nonneg.trans x.le) f z

end OAI.NumberTheory.Langlands.FundamentalCurve
