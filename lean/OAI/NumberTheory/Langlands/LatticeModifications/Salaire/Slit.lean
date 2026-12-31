module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
public import OAI.NumberTheory.Langlands.PayProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Slab
import OAI.NumberTheory.Langlands.LatticeModifications.ExactSends

/-!
Slab of a wage slit.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
 {U : UFrame I} {p : Lamps M} {Z : Type}

def slab (w : Wage U p Z) (r : Wage.Rates Z) (b : ℚ) (z : Z) : Slab U p where
  wide x := w.pose x b
  pay x := r.net x b z
  k x a := w.slit x b a z

lemma slab_good {s : Station I} {w : Wage s.U p Z} {r : Wage.Rates Z} {b : ℚ} (z : Z)
    [GeneralizedBooleanAlgebra Z] [LengthComplete (bowl s.U p).C]
    (av : Availability s.U p)
    (pay : Wage.Pays s w r) {v}
    (pose : w.pose v b) (near : Radial w r v b) :
    (slab w r b z).GoodAt s v where
  here := pose
  near := near.1
  cont := near.2 z
  charge wv sw := by
    have h := pay.amount wv sw
    have l := h.slit_lower av z
    rw [h.cut, h.earn] at l
    exact le_trans (mul_sub ..).le l
  sends wv a t width yr f := by
    have h := pay.sends wv a pose t width yr f
    exact le_inf (((mealMap _ _ f).push_mono inf_le_left).trans h.carries)
      (((mealMap _ _ f).push_mono inf_le_right).trans (h.sends z))
  through a t yr f i := by
    have h := pay.sends pose a pose t le_rfl yr f
    have p := pay.amount pose a
    have p' := pay.amount pose t
    change Mor.push _ (_ ⊓ _) = _ ⊓ _
    rw [i.monic.push_inf, p.revenue.push_tight p'.revenue i h.sends z]
    refine congrArg (· ⊓ _) ((len_faithful _).sb_eq h.carries ?_)
    rw [Length.sb_push_monic _ i.monic, p.cut, p'.cut]

end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
