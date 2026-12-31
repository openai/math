module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceLimit
public import OAI.NumberTheory.Langlands.Under
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-! # Minting in the limit

An arithmetic limit for a constant system puts compatible scalar
actions across the rank ultralimit. The functor `under` is linear to
the unrestricted limit provided `m.g` is.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ArithmeticIntersections Arith ED Space
open scoped Ac

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
    (l : ALim U (fun _ => R) m)
    {s : Scalar R} {t : Scalar T}
    (matchUnit : ∀ a, l.pass.unit.mor l.pass.unit (fun _ => s a) = t a)
include matchUnit

private theorem integral (a) :
    let b := l.pass.unit
    let f := UISeq.mor b.source b.source (fun _ => s a)
    T.obj.map (l.b.map f) = tScalar (t a) _ := by
  intro b f
  let e : IsoA (T.obj (l.b b.source)) (tUnit T.C) := b.iso
  have ht : e.inv ≫ₐ T.obj.map (l.b.map f) ≫ₐ e.hom = t a := matchUnit a
  apply e.inv_isIso.cancel_left.mp
  apply e.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, ht, ← tScalar_nat, tScalar_unit, Mor.seq_assoc]
  simp

section
variable [Space T.G] [Space L.G] (hm : Linear m.g) (ht : Mint t)
include ht hm

private theorem target (a) :
    let b := l.pass.unit
    let f := UISeq.mor b.source b.source (fun _ => s a)
    l.g.map (l.closed.genT.map f) = scalar _ a := by
  intro b f
  let A : T.Bundle := l.b b.source
  have h : T.gen.map (l.b.map f) = scalar A.gen a := by
    change A.map A (T.obj.map (l.b.map f)) = _
    exact (congrArg _ (integral l matchUnit a)).trans (ht _ _)
  let e : IsoA (m.g A.gen) (l.g (l.closed.genT b.source)) := l.fiber.app b.source
  apply e.hom_isIso.cancel_left.mp
  calc _
      = m.g.map (T.gen.map (l.b.map f)) ≫ₐ e.hom := (l.fiber.natural f).symm
    _ = scalar _ a ≫ₐ e.hom := congrArg (· ≫ₐ e.hom) ((congrArg _ h).trans (hm _ _))
    _ = _ := nat a e.hom

variable [Serre.Available.{0}] [Space R.G] [SpaceTensor R.G] [SpaceTensor L.G]

set_option backward.isDefEq.respectTransparency.types false in
theorem linear_under (hs : Mint s) : Linear l.under.toAF := by
  let P := ALim.plan U (fun _ => R)
  refine linear_of_unit_test l.under (.refl _) fun a => ?_
  let X := tUnit P.cat
  let b := l.pass.unit
  let f := UISeq.mor b.source b.source (fun _ => s a)
  let g := fun i => scalar (X.rep i) a
  have h : P.raw X X g = l.closed.genT.map f := by
    refine P.seqMor_ext (fun i => ?_)
    have hi : R.unit.map R.unit (tScalar (s a) (tUnit R.C)) = scalar _ a := hs _ _
    rw [tScalar_unit] at hi
    exact hi.symm
  calc _
      = l.under.map (P.map X X g) := congrArg _ (scalar_cat P _ _)
    _ = l.g.map (P.raw X X g) := l.under_map X X g
    _ = l.g.map (l.closed.genT.map f) := congrArg _ h
    _ = _ := target l matchUnit hm ht a

end

/-- Threading scalars. In particular this shows
`b.Threads b (scalar X a) (tScalar (t a) b.B.obj)` for any Boat b,
by taking `e := b.e`. -/
theorem scalar_threads [Serre.Available.{0}] [Space R.G] [SpaceTensor R.G]
    (hs : Mint s) (ht : t.Valid) {A : T.Bundle} {X}
    (e : IsoA (m.g A.gen) (l.under X)) (a : K0) :
    m.g.map (A.map A (tScalar (t a) A.obj)) ≫ₐ e.hom =
      e.hom ≫ₐ l.under.map (scalar X a) := by
  obtain ⟨_, _, h⟩ := mint_generic ht
  let := Space.along m.gT
  let := SpaceTensor.along m.gT
  have hm : Linear m.g := linear_along m.gT
  rw [h, hm, linear_under l matchUnit hm h hs, nat]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
