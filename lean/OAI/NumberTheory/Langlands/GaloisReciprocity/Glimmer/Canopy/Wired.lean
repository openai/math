module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Lantern
public import OAI.NumberTheory.Langlands.BlochKato.StageValueAPI
import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.StitchPrice
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Lamp wire payout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure Fam Descent

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)
open Lab EN

variable {b W} (S : Roll K)

namespace Canopy

variable (L : b.Canopy W)

def launder (a : ℝ) (i) := (L i).point.scale a

lemma launder_blind (a) : L.blind.launder a = 0 := by
  funext i
  simp [blind, launder]

end Canopy

variable [Annuli.Pricer] (hb : b.Valid)
include hb

variable {S} [HaveMarker] [BasicAPI] [AxisAPI] [RRAPI]
  {H : W.Booth (C.surface S n)} {heat : Heat W.Ext}
  (hk : (H.kit heat).Valid)
  {L : b.Canopy W} {x f R}
  (h : L.Covers x f R) {a θ : ℝ}
  (ha : 0 ≤ a) (ht : R ≤ θ)

include hk h ha ht

namespace Canopy.Covers


variable [OrdinaryAPI] [Scope.RoomAPI] [Fintype (C.surface S n).Bad]

lemma price :
    (H.exhibit (L.pleat a θ)).Admissible ∧
    (H.exhibit (L.pleat a θ)).charges = -(C.surface S n).D.deg
      ((C.surface S n).rel (L.pleat a θ).mean) ∧
    (H.cart heat).price (b.lamp C S n).d (L.launder a) 0 =
      (H.exhibit (L.pleat a θ)).chi.toReal -
        (C.surface S n).form ((C.surface S n).rel (L.pleat a θ).mean) := by
  have := H.sound
  let y : ∀ i, _ := fun i => a • (L i).y
  have Y : L.launder a = fun i => (L i).frame.point (y i) := by
    funext i
    exact (CellFrame.point_scale _ _ ha).symm
  rw [Y]
  refine hk.meter.stitch (h.pleat_valid hb ha ht) (a := b.patch C n)
    (hb.lamp_good C S n).tray (fun _ => a * θ) y (fun i => ?_) (fun i j => ?_)
  · change ((L i).frame.point (y i)).mean = 0
    rw [← congrFun Y i]
    rw [launder,Score2.toScore_scale, Score.mean_scale _ ha,h.mean_point,mul_zero]
  · simp [pleat,y,mul_sub]

lemma knit : H.Knit (L.pleat a θ) (L.blind.pleat a θ) := by
  have t := h.price hb hk ha ht
  have u := h.blind.price hb hk ha ht
  refine ⟨h.pleat_valid hb ha ht,h.blind.pleat_valid hb ha ht,h.pleat_mean ..,
    t.1.finite,u.1.finite,?_⟩
  rw [t.2.1,u.2.1,h.pleat_mean]

lemma payout :
    H.payout (L.pleat a θ) (L.blind.pleat a θ) =
      (H.cart heat).price (b.lamp C S n).d (L.launder a) 0 -
      (H.cart heat).price (b.lamp C S n).d 0 0 := by
  rw [(h.price hb hk ha ht).2.2, ← L.launder_blind a,
    (h.blind.price hb hk ha ht).2.2,h.pleat_mean,sub_sub_sub_cancel_right]
  rfl

end Canopy.Covers
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
