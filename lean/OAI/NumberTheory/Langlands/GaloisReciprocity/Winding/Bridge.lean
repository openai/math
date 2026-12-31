module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.LossFree
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Payment
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Changing width for payments

A bundle morphism transferring slots, locally free on the uncolored
master band, transports the scalar and strike losses exactly.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price
open scoped Ac

variable {R : Arith} [R.Coherent] {v : R.Place} {K : GField} {b : ℝ}

structure Bridge (s : Arith.Specialization v) (X X' : R.Bundle)
    (P : Profile K.G → X.Cut) (P' : Profile K.G → X'.Cut)
    (I : FBand b) (c : K.G → ℝ) (f : Mor X.obj X'.obj) : Prop where
  push (a) : (X.map X' f).push (P a) = P' a
  free : s.FreeOn X X' f (P (coat I c))

variable {X X' Y : R.Bundle} {P : Profile K.G → X.Cut} {P' : Profile K.G → X'.Cut}
    {I : FBand b} {c : K.G → ℝ} {f : Mor X.obj X'.obj} {s : Arith.Specialization v}

lemma push_piece (h : ∀ a, (X.map X' f).push (P a) = P' a)
    (g : K.G) (u : ℝ → ℝ) (m : Score2 Y.Cut) :
    ((X.tensor Y).map (X'.tensor Y) (f ▷ₐ Y.obj)).push (piece X Y P I g u m) =
      piece X' Y P' I g u m := by
  rw [Arith.Bundle.map_tensor, Arith.Bundle.map_aid,
    piece, piece, IndepPair.wound, IndepPair.wound]
  refine ((Mor.gc _).l_iSup).trans ?_
  exact iSup_congr fun t => by
    rw [Sb.rect_eq_tensor, Sb.push_tensor, h, Mor.aid_push, Sb.rect_eq_tensor]

variable [s.Good]

omit [R.Coherent] in
lemma Bridge.scalar (h : Bridge s X X' P P' I c f) (hp : Monotone P) :
    scalarLoss s X P I c = scalarLoss s X' P' I c := by
  rw [scalarLoss,scalarLoss,← s.lossAt_len,← h.free.loss .total
    (fun g => hp (stamp_le_coat I c g))]
  simp [h.push, s.lossAt_len, stamps]

lemma Bridge.pieces_loss (h : Bridge s X X' P P' I c f) (hp : Monotone P)
    {len} (hl : v.Focus len) {a : K.G → ℝ → ℝ} (ha : ∀ g t, a g t ≤ c g)
    (m : K.G → Score2 Y.Cut) :
    s.lossAt len (X.tensor Y) (pieces X Y P I a m) =
      s.lossAt len (X'.tensor Y) (pieces X' Y P' I a m) := by
  rw [← (h.free.lft Y).loss hl]
  · exact congrArg _ (funext fun _ => push_piece h.push ..)
  · intro g
    rw [pieces, piece, IndepPair.wound]
    refine iSup_le fun t => ?_
    have hm := hp ((monotone_stamp I g (ha g t)).trans (stamp_le_coat I c g))
    exact inf_le_of_left_le (OrderHomClass.mono (Sb.pair X.gen Y.gen).left hm)

lemma Bridge.payment (h : Bridge s X X' P P' I c f) (hp : Monotone P) (hc : 0 ≤ c)
    (m : K.G → Score2 Y.Cut) (κ D : ℝ) :
    Payment s X Y P I m c κ D ↔ Payment s X' Y P' I m c κ D := by
  have hl z : s.loss (X.tensor Y) (strike X Y P I m c κ z) =
      s.loss (X'.tensor Y) (strike X' Y P' I m c κ z) :=
    h.pieces_loss hp .total (fun g t => (clip_mem hc z g t).2) m
  simp only [Payment,h.scalar hp,hl]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
