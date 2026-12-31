module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead

/-!
# Generic slot laws (API)

Basic scalar slot calculus and raw reads. No PEEL here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory OrderDual
open scoped Ac

variable {R : Arith} {K : Sky} (S : Seat R K)

def cylCut (C N : R.Bundle) (w : ℝ) (X : S.Ecut C w) :
    S.Ecut (C.tensor N) w :=
  toDual ((tAssoc _ _ _).hom.push ((tRight N.gen).sub X.ofDual))

def isoCut (C D : R.Bundle) (e : IsoA C.gen D.gen)
    (w : ℝ) (X : S.Ecut C w) : S.Ecut D w :=
  toDual (((S.t.T w).gen ◁ₐ e.hom).push X.ofDual)

/-- Extend on the right. -/
def cyl (C N : R.Bundle) (x : S.Ink C) : S.Ink (C.tensor N) :=
  fun w ↦ S.cylCut C N w (x w)

/-- Generic change of coefficient. -/
def changeCoeff (C D : R.Bundle) (e : IsoA C.gen D.gen) (x : S.Ink C) : S.Ink D :=
  fun w ↦ S.isoCut C D e w (x w)

/-- Generic scalar slot laws, with radices on generic cuts. -/
structure Generic : Prop where
  usable : S.t.uses.Nonempty
  slot_mono (C) {w : ℝ} {F G : Profile K.G}
      (hw : 0 ≤ w) (h : F.toFun ≤ᵐ[K.κ] G) : S.slot C w F ≤ S.slot C w G
  slot_bot (C) {w} (hw : 0 ≤ w) : S.slot C w 0 = ⊥
  slot_sup (C) {w} (hw : 0 ≤ w) (F G) :
    S.slot C w (F ⊔ G) = S.slot C w F ⊔ S.slot C w G
  slot_inf (C) {w} {F G : Profile K.G} (h : (F ⊔ G).mass ≤ w) :
    S.slot C w (F ⊓ G) = S.slot C w F ⊓ S.slot C w G
  rk_slot (C) {w} (hw : 0 ≤ w) (F) :
    rk (S.slot C w F) = min F.mass w * C.rank
  rad_slot (C) {q v w} (hq : q ∈ S.t.uses) (hv : 0 ≤ v) (h : v ≤ w) (F) :
    S.rad C q v w (S.slot C w F) = S.slot C v F
  rk_rad (C) {q v w} {F : Profile K.G} {X}
      (hq : q ∈ S.t.uses) (hv : F.mass ≤ v) (h : v ≤ w) (hx : X ≤ S.slot C w F) :
    rk (S.rad C q v w X) = rk X
  rad_onto (C) {q v w} {F : Profile K.G} {Y}
      (hq : q ∈ S.t.uses) (hv : F.mass ≤ v) (h : v ≤ w) (hy : Y ≤ S.slot C v F) :
    ∃ X ≤ S.slot C w F, S.rad C q v w X = Y

/-- Raw reads: closure, resize, occupancy. -/
structure ReadLaw : Prop extends S.Generic where
  draw (C F X) : S.Read C F (S.draw C F X)
  cyl (C N) {F x} (hx : S.Read C F x) : S.Read (C.tensor N) F (S.cyl C N x)
  changeCoeff (C D e) {F x} (hx : S.Read C F x) : S.Read D F (S.changeCoeff C D e x)
  resize (C) {F x W} (hx : S.ReadAbove C F x W) :
    S.Normal C F (S.resize C F x)
  resize_eq (C) {F x W} (hx : S.ReadAbove C F x W) {w}
      (hw : max W F.mass < w) :
    S.resize C F x w = x w
  occupation (C) {F x} (hx : S.Read C F x) : S.Occupation C F x (S.occ C F x)
  occ_draw (C F X) :
    ∀ᵐ z ∂K.κ, S.occ C F (S.draw C F X) z = rk X * F z
  occ_cyl (C N) {F x} (hx : S.Read C F x) :
    ∀ᵐ z ∂K.κ, S.occ _ F (S.cyl C N x) z = N.rank * S.occ C F x z
  occ_changeCoeff (C D e) {F x} (hx : S.Read C F x) :
    (S.occ _ F (S.changeCoeff C D e x)).toFun =ᵐ[K.κ] S.occ C F x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
