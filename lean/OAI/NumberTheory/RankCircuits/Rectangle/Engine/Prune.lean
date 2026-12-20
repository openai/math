/- Changed for OAI.NumberTheory.EllipticRank: fair boat. Prune geometry moved to Basin -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Params

namespace Boat

variable [PrismAPI] {z : Boat} [Fair z] {p : HPrime} {X : z.Stage} {K L : z.soil p}

lemma Paints.prunes {g : X.obj ⟶ₕ X.obj} {f}
    (h : Paints X X g K (z.prune (z.placeFlag f)))
    (s : Fits X K L) (U : X.Sub) :
    g.image U ≤ U := by
  rw [g.image_le]
  rintro o _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,t⟩ := z.color_prune s.hp (U.hi.trans s.master) hx f
  rw [g.mem_preimage, show g (X.view x (U.hi hx)) = X.view y (U.hi hy) from
    (h.iff s _ _).mpr (Tint.mono t s.low), HX.Obj.Sub.view_mem]
  exact hy

end Boat
end OAI.NumberTheory.RankCircuits.Square
