module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
public import OAI.NumberTheory.Langlands.ResolutionMinus
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.AF.DensityFull
import OAI.NumberTheory.Langlands.RawPP.Hom.PPImage
import OAI.NumberTheory.Langlands.RawPP.PPClosure
import OAI.NumberTheory.Langlands.TFunAcross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Horizontal PP generation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B} {s : Seat F}
    {Z : Set R.UnitForm}

theorem coherent_dense (s : Seat F) (g : F.MinusGenerates Z) :
    s.i.SubquotDense :=
  (g.coherent.of_iso s.ci.symm.toAI).of_seq

theorem span (hs : s.Good) (g : F.MinusGenerates Z) (C : s.i.pp.Closed)
    (sat : ∀ ⦃X : W⦄ ⦃x⦄, (F.bundle X).Rational x →
      C.mem ((s.ciso X).inv.push ((F.bundle X).sat x)))
    (dark : ∀ (X : W), ∀ u ∈ Z, C.mem ((s.ciso X).inv.push ((F.bundle X).dark u))) :
    ∀ ⦃A⦄ (V : Sb (s.i A)), C.mem V := by
  have wire (X) (V : Sb (s.i (s.wire X))) : C.mem V := by
    have he : (s.ciso X).inv.push ((s.ciso X).hom.push V) = V := by
      rw [← Mor.seq_push]; simp
    rw [← he]
    refine g.spans (s.ci.symm.ppHom.comap (C.pull s.wire.toAF)) ?_ dark _
    intro Y y U h
    rw [← h.sat_eq]
    exact sat ⟨U,h.1⟩
  intro A V
  obtain ⟨X,B,i,f,hi,hf⟩ := hs.dense A
  have h : C.mem ((s.i.map i).push ((s.i.map f).pull V)) := wire _ _

  have k : C.mem ((s.i.map f).push ((s.i.map i).pull _)) := C.map f (C.pre i h)
  rwa [(hs.exact.map_monic hi).pull_push, (hs.exact.map_epic hf).push_pull] at k

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
