module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Turn.Mixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-!
Safety by compact packet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup _root_.Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

open _root_.MeasureTheory

variable (b : Boat T)

abbrev date := b.P.toProfile.fiber b.χ

abbrev law := (roof T).compactLaw b.χ.label

variable [HaveCompactArc] [B.Valid]

abbrev lens (z) := (z : (roof T).CompactPt).read (b.date z)

structure Glow where
  rel : ∀ {X}, b.box.pred X → (∀ z, (b.lens z).pred X) → Prop
  leg {X Y : B.R.NG} (m) (f : Mor X Y) :
    rel (b.hint.sp (b.leg m f))
      (fun z => (b.χ.mixed z (b.date z) m).sp ((roof T).panel f))
  top (X) : rel (⊤ : b.box.pred X) (fun _ => ⊤)
  inf {X} {p q : b.box.pred X} {u v} :
    rel p u → rel q v → rel (p ⊓ q) (fun z => u z ⊓ v z)
  map {X Y} (f : Mor X Y) {p u} :
    rel p u → rel (b.box.map f p) (fun z => (b.lens z).map f (u z))
  pre {X Y} (f : Mor X Y) {p u} :
    rel p u → rel (b.box.pre f p) (fun z => (b.lens z).pre f (u z))
  rank {X} {p : b.box.pred X} {u} (h : rel p u) :
    rk p = ∫ z, rk (u z) ∂b.law
  integrable {X} {p : b.box.pred X} {u} (h : rel p u) :
    Integrable (fun z => rk (u z)) b.law

theorem shining : Nonempty b.Glow := by
  let j := b.atlas.isTape.arc b.χ.label
  have a := b.atlas.isTape.arcLaws b.χ.label
  have mult : j.mult = 1 := a.mult.trans b.atlas.mult
  have hd : Arc.EndDate b.law b.width b.date := b.χ.endDate le_rfl
  have s := a.shows hd
  have endpt := s.den_bot (b.χ.integral_fiber b.P.toProfile)
  obtain ⟨w⟩ := s.walk_zero
  refine ⟨⟨w.rel, ?_, ?_, fun h k => w.inf h k, ?_, ?_, ?_, fun h => w.integrable h⟩⟩
  · intro X Y m f
    let p := (roof T).panel f
    have c := w.cut (b.χ.forArc m p)
    rw [s.gCut_zero] at c
    cases m
    · have e : b.hint.sp (b.leg false f) = j.wCut b.width b.date (b.χ.residue p) := by
        rw [a.clear hd (b.χ.tangent_read.mem p), endpt, sup_bot_eq]
        exact b.χ.tangent_read.cyl b.wrap p
      rw [e]
      exact c
    · have e : b.hint.sp (b.leg true f) = j.wCut b.width b.date p :=
        a.jet (f := b.P.toProfile) le_rfl rfl p
      rw [e]
      exact c
  · intro X
    have e := w.top X
    rw [s.den_zero] at e
    exact e
  · intro X Y f p u h
    have e := w.map f h
    rw [endpt, sup_bot_eq] at e
    exact e
  · intro X Y f p u h
    have e := w.pre f h
    rw [s.den_zero, inf_top_eq] at e
    exact e
  · intro X p u h
    have e := w.rank h
    rw [mult, endpt, RankPP.rk_bot, add_zero, one_mul] at e
    exact e

namespace Glow

variable {b} (w : b.Glow) {X Y Z : B.R.N}

theorem fn {R : b.box.pred (bip X Y)} {u} (h : w.rel R u)
    (g : ∀ z, (b.lens z).IsFn (u z)) : b.box.IsFn R := by
  constructor
  · apply eq_of_le_of_rk_ge le_top
    change _ ≤ rk (b.box.map bip.fst R)
    rw [w.rank (w.map bip.fst h), w.rank (w.top _)]
    exact (integral_congr_ae (.of_forall fun z => congrArg rk (g z).1)).ge
  · symm
    apply eq_of_le_of_rk_ge bot_le
    change rk (b.box.pre bip.inr R) ≤ _
    rw [w.rank (w.pre bip.inr h), RankPP.rk_bot]
    refine le_of_eq ((integral_congr_ae ?_).trans (integral_zero ..))
    exact .of_forall fun z => (congrArg rk (g z).2).trans (RankPP.rk_bot ..)

theorem seq {R : b.box.pred (bip X Y)} {Q : b.box.pred (bip Y Z)}
    {u v} (h : w.rel R u) (k : w.rel Q v) :
    w.rel (b.box.ran (b.box.seq R Q))
      (fun z => (b.lens z).ran ((b.lens z).seq (u z) (v z))) :=
  w.map _ (w.map _ (w.inf (w.pre _ h) (w.pre _ k)))

theorem deficiency {p : b.box.pred X} {u} (h : w.rel p u) :
    Integrable (fun z => gap ⊤ (u z)) b.law ∧
    gap ⊤ p = ∫ z, gap ⊤ (u z) ∂b.law := by
  simp only [gap, top_inf_eq]
  refine ⟨(w.integrable (w.top X)).sub (w.integrable h), ?_⟩
  rw [w.rank (w.top X), w.rank h]
  exact (integral_sub (w.integrable (w.top X)) (w.integrable h)).symm

end Glow

variable [HaveSpectrum] [HaveMixed] [(roof T).Day] [(roof T).CoreScores]

theorem safe : b.Safe := by
  obtain ⟨w⟩ := b.shining
  have hd : 0 ≤ b.date := b.P.toProfile.fiber_nonneg _
  constructor
  · intro X Y f hf
    exact w.fn (w.leg true f) fun z => b.χ.mixed_fn z true hf (hd z)
  · intro X Y t
    have h := w.deficiency (w.seq (w.leg (!t.aim) t.i) (w.leg t.aim t.p))
    exact h.2.le.trans (t.integral_charge_le b.χ hd h.1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
