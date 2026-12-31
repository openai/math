module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SamePrice.Return
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Mirror.MirrorTensor

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem

/-!
# Returning prices on joins of rectangles

Given a compatible Galois projection, compare the restricted primal
kernel to the spindle slots. This time use sparse compatibility of
epoch motions, not relying on integral matching for general labels.
-/

open Winding ArithmeticIntersections Arith Mixed OrderDual

namespace Valuation

variable {E : Base} {R : Arith} {K : Sky}
  (r : Reversal E.R R) (k : Seat R K)
  (s : Spindle E.R) {F : GField} (π : K.G →ₜ* F.G)

/-- Wire by reversing the seat. -/
@[instance_reducible] def back (w : ℝ) : EpochWire E.R F.G :=
  ⟨r.symm.bundle (k.t.T w), fun f => r.symm.cut (k.l.kernel w (f.pull π))⟩

/-- Wire on the spindle. -/
@[instance_reducible] def forward (s : Spindle E.R) (F : GField) (w : ℝ) :
    EpochWire E.R F.G :=
  ⟨s.X w, s.slot w F⟩

section

variable (w : ℝ) {C : E.R.Bundle} {Y : R.Bundle} (n : Mirror r C Y)

/-- Identify emitter cuts on the reversed wire with seat cuts. -/
def relay : ((back r k π w).bundle.tensor C).Cut ≃o k.Ecut Y w :=
  ((Mirror.bounce r _).tensor n).cut

theorem relay_left (f : Profile F.G) :
    relay r k π w n ((Sb.pair _ _).left ((back r k π w).slot f)) =
      k.slot Y w (f.pull π) := by
  apply ofDual.injective
  let m : Mirror r (back r k π w).bundle (k.t.T w) := Mirror.bounce r _
  have hc : (m.cut ((back r k π w).slot f)).ofDual = k.l.kernel w (f.pull π) :=
    Mirror.bounce_cut _
  rw [relay, Sb.pair_left, Mirror.tensor_right, hc]
  rfl

theorem relay_right (y : C.Cut) :
    relay r k π w n ((Sb.pair _ _).right y) = k.st Y w (n.cut y) := by
  apply ofDual.injective
  exact Mirror.tensor_left (Mirror.bounce r _) n y

theorem relay_ht [NeutralTensor E.R] (h : (back r k π w).bundle.Neutral) (hc : C.Neutral) (x) :
    k.ht Y w (relay r k π w n x) = -((back r k π w).bundle.tensor C).d x := by
  let m : Mirror r (back r k π w).bundle (k.t.T w) := Mirror.bounce r _
  change -((k.t.T w).tensor Y).d ((m.tensor n).cut x).ofDual = _
  rw [(m.tensor n).d_cut, (h.tensor hc).deg, EReal.coe_zero, sub_zero]

end

variable [E.R.Coherent] [NeutralTensor E.R]

private abbrev join (Q : EpochWire E.R F.G) {C : E.R.Bundle}
    {ι : Type} (f : ι → Profile F.G) (y : ι → C.Cut) : (Q.bundle.tensor C).Cut :=
  ⨆ i, (Sb.pair Q.bundle.gen C.gen).rect (Q.slot (f i)) (y i)

private theorem cost (matchCosts : WireMatch E) {w : ℝ} {Q Q' : EpochWire E.R F.G}
    (h : GoodWire E F Q w) (h' : GoodWire E F Q' w)
    (hr : Q.bundle.rank = Q'.bundle.rank)
    {C : E.R.Bundle} (hc : C.Neutral)
    {ι : Type} (f : ι → Profile F.G) (y : ι → C.Cut) :
    -(Q.bundle.tensor C).d (join Q f y) = -(Q'.bundle.tensor C).d (join Q' f y) := by
  have g := matchCosts h' h
  obtain ⟨_,a,_⟩ := h
  obtain ⟨_,b,_⟩ := h'
  rw [hr, div_self b.rank_pos.ne'] at g
  rw [← (a.neutral.tensor hc).coe_height, ← (b.neutral.tensor hc).coe_height,
    join, g.weighted hc, ENNReal.ofReal_one, one_mul]

variable [R.Coherent]

private theorem price {w : ℝ} (h : (back r k π w).bundle.Neutral)
    {C : E.R.Bundle} (hc : C.Neutral)
    {ι : Type} (f : ι → Profile F.G) (y : ι → C.Cut) :
    k.ht (r.bundle C) w
      (⨆ i, k.slot (r.bundle C) w ((f i).pull π) ⊓ k.st (r.bundle C) w (toDual (r.cut (y i)))) =
      -((back r k π w).bundle.tensor C).d (join (back r k π w) f y) := by
  have hz (y : C.Cut) : (Mirror.refl r C).cut y = toDual (r.cut y) :=
    ofDual.injective (Mirror.refl_cut y)
  rw [← relay_ht r k π w (Mirror.refl r C) h hc, join, OrderIso.map_iSup]
  simp_rw [IndepPair.rect, map_inf, relay_left, relay_right, hz]

theorem samePrice (matchCosts : WireMatch E)
    (hb : ∀ w, 0 < w → GoodWire E F (back r k π w) w)
    (hf : ∀ w, 0 < w → GoodWire E F (forward s F w) w)
    (hr : ∀ w, 0 < w → (k.t.T w).rank = (s.X w).rank) :
    k.SamePrice r s F π := by
  constructor
  intro w hw C hc _ ι f y
  refine (price r k π ?_ hc f y).trans
    (cost matchCosts (hb w hw) (hf w hw)
      ((r.symm.rank_bundle _).trans (hr w hw)) hc f y)
  obtain ⟨_,a,_⟩ := hb w hw
  exact a.neutral

end Valuation
end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
