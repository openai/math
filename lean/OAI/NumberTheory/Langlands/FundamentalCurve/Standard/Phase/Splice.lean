module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Part
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Twin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat

/-!
# Splicing framed gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED ArithmeticIntersections Arith
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]
variable {D A B : Diagram d R.B} {X : R.Bundle}

/-- Projector in the calibrated coordinates. -/
def Tunes (g : Gauge D X) (p : EndD D) (u : Mor X.gen X.gen) :=
  ∀ W, u ≫ₐ (g.e W).inv = (g.e W).inv ≫ₐ p W

def ClearGain (g : Gauge D X) :=
  ∀ W, X.Rat (D W) (g.e W).inv

variable {g : Gauge D X} {p : EndD D} {u : Mor X.gen X.gen}

lemma Tunes.other (h : Tunes g p u) : Tunes g (other p) (aid _ - u) := by
  intro W
  rw [Phase.other,Mor.sub_seq,Mor.seq_sub,h,Mor.aid_seq,Mor.seq_aid]

abbrev liftPart (g : Gauge D X) (a : Part p A) W := (g.e W).inv ≫ₐ a.send W

lemma Tunes.lift (h : Tunes g p u) (a : Part p A) W : Outlet u (liftPart g a W) := by
  obtain ⟨r,s,t⟩ := a.range W
  refine ⟨r ≫ₐ (g.e W).hom,?_,?_⟩
  · rw [liftPart, ← Mor.seq_assoc, Mor.seq_assoc _ _ r,s, ← h,Mor.seq_assoc,
      IsoA.inv_hom,Mor.seq_aid]
  · rw [liftPart,Mor.seq_assoc,IsoA.hom_inv_seq,t]

variable {k C : Type} [Field k] [Algebra K0 k] [CommRing C] [Algebra k C]
    {F : Framed k d C} {ρ : C → Mor X.gen X.gen}

lemma liftPart_nat (read : g.Reads F ρ) (a : Part p A)
    {W V} (f : Division.Arrow W V) :
    liftPart g a W ≫ₐ R.gen.map (A.map f) = ρ (F.eval f) ≫ₐ liftPart g a V := by
  rw [← read, Gauge.op,liftPart,liftPart,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,
    IsoA.hom_inv_seq,a.natural]

abbrev mute (B : Diagram d R.B) := B.subst (0 : Matrix d d GaussRat)
abbrev splice (A B : Diagram d R.B) := duetD A (mute B)

lemma Tunes.splice_reads [Division.Laws] (h : Tunes g p u) (r : ClearGain g)
    (read : g.Reads F ρ)
    (a : Part p A) (b : Part (Phase.other p) B)
    (σ : C × C → Mor X.gen X.gen)
    (law : ∀ x y, σ (x,y) = (ρ x ≫ₐ u) + (ρ y ≫ₐ (aid _ - u))) :
    ∃ g' : Gauge (splice A B) X, ClearGain g' ∧ g'.Reads (twinFrame F) σ := by
  let m : Matrix d d GaussRat := 0
  let clip (W) := quilt (liftPart g a W) (liftPart g b (W.pull m))
  have iso W : (clip W).IsIso := quilt_iso (h.lift a W) (h.other.lift b _)
  let g' : Gauge (splice A B) X := ⟨fun W => (iso W).iso.symm⟩
  refine ⟨g', fun W => ?_,?_⟩
  · exact quilt_rat ((r W).seq (a.rat W)) ((r _).seq (b.rat (W.pull m)))
  intro W V f
  rw [Gauge.op,← Mor.seq_assoc]
  have sq : (g'.e W).inv ≫ₐ R.gen.map ((splice A B).map f) =
      σ ((twinFrame F).eval f) ≫ₐ (g'.e V).inv := by
    change clip W ≫ₐ R.gen.map (bip.map (A.map f) (B.map (Division.pull m f))) =
      σ (F.eval f, F.eval (Division.pull m f)) ≫ₐ clip V
    rw [law]
    apply quilt_nat
    · rw [liftPart_nat read,Mor.add_seq,Mor.seq_assoc,Mor.seq_assoc,
        (h.lift a V).fix,(h.lift a V).stop,Mor.seq_zero,add_zero]
    · have j := h.other.lift b (V.pull m)
      have stop : u ≫ₐ liftPart g b (V.pull m) = 0 := by simpa using j.stop
      rw [liftPart_nat read,Mor.add_seq,Mor.seq_assoc,Mor.seq_assoc,j.fix,
        stop,Mor.seq_zero,zero_add]
  rw [sq,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
