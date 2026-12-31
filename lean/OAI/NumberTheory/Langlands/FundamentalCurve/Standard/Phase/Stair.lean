module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.PadDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Reset
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat

/-!
# A player downstairs, a carrier upstairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

abbrev Incl := BasedMap (T.low.horiz false).F (T.high.horiz false).F

/-- Going upstairs. -/
structure Stair where
  i : Incl T
  agrees {X : B.R.NG} (f : Mor (T.low.wire X).gen (T.low.wire X).gen) :
    T.high.liftArrow (i.arrow f) = T.low.liftArrow f
  reset (k : T.K) : Reset i (T.high.D.translate false (1,k))

variable {T}

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

structure Negative (s : Stair T) (A : T.low.H.Bundle)
    extends Reel T.K (s.i.bundle A) where
  cover {e} : Thin e → ∀ k : T.K,
    (s.reset k).Sends A (proj e) (proj ((· * k⁻¹) ⁻¹' e))
  depth (q : LieQuotient T.K) :
    ∃ b, Safe T q b ∧ ∀ e, Through q e → ∀ p : Nat.Primes, ∀ x : T.high.CompactPt,
      x.label = p → b p ≤ x.depth (s.i.bundle A) (s.i.bundle A) (proj e)

variable {A Z : T.low.H.Bundle} {s : Stair T} {w : B.pool.Word}

namespace Negative

variable (a : Negative s A)
    {j : IsoA (A.tensor Z).gen (T.low.wire w.baseObj).gen}
    (h : (A.tensor Z).StrictIso _ j)

def cam (s : Stair T) (h : (A.tensor Z).StrictIso _ j) :
    Camera T.high ((s.i.bundle A).tensor (s.i.bundle Z)) w :=
  ⟨_, (rig_strict s.i j h).hom.rat⟩

variable (j)

/-- Displayed projection. -/
def play (e) :=
  stroke (rig s.i j) (rig s.i j) (a.proj e ▷ₐ (s.i.bundle Z).gen)

abbrev dial : T.canvas.Dial :=
  fun e => B.put w (T.high.liftArrow (a.play j e))

variable {j}
include h

lemma regular {e} (t : Thin e) :
    (T.high.wire w.baseObj).Rat _ (a.play j e) :=
  let u := rig_strict s.i j h
  u.inv.rat.seq (((a.rat t).tensor (s.i.bundle Z).rat_aid).seq u.hom.rat)

omit h in
lemma idem {e} (t : Thin e) :
    a.play j e ≫ₐ a.play j e = a.play j e := by
  have k := stitch (rig s.i j) (rig s.i j) (a.proj e ▷ₐ (s.i.bundle Z).gen)
  apply (k.seq k).mono
  erw [← tMap_seq,a.toReel.idem t,Mor.aid_seq]
  exact k

variable [T.high.WindowDepth] [B.R.Spot]

lemma live : Live T (a.dial j) where
  cov {e} t k := by
    have r : T.high.wires.score.rat (T.high.liftArrow (a.play j e)) :=
      ⟨_, a.regular h t, rfl⟩
    refine ((T.high.frame_good.pres w).tr _ r).trans ?_
    change B.put w (T.high.wires.tr _ _) = _
    rw [Level.tr_liftArrow]
    unfold play
    erw [shot_pad _ j (a.cover t k)]
    rfl
  floor q := by
    obtain ⟨b,m,d⟩ := a.depth q
    refine ⟨b,m,fun e t => ⟨?_,?_⟩⟩
    · exact (T.high.frame_good.pres w).rat_iff.mpr ⟨_, a.regular h t.thin, rfl⟩
    · rintro p _ ⟨x,u,rfl⟩
      exact deepen (s.i.bundle Z) (cam s h) (rig_strict s.i j h)
        (a.rat t.thin) _ (d e t p x u)

lemma stock {l} (r : w.rows = {l}) : Stock T l (a.dial j) :=
  ⟨⟨w, _, a.toReel.pad _, cam s h, fun _ => rfl, a.live h⟩, r⟩

end Negative
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
