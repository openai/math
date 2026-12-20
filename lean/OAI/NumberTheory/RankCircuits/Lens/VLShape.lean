/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Lens.VLWindow
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


/-- Shape of a vertical lens model, hot side only. Error θ is the
vertical window correction (0 in ratio mode). -/
structure VLShape (z : Station) (s : Slot) (p : HPrime) (θ : ℝˢ)
    {Y : z.H.Obj} (E : RadialView Y) (f : ℕˢ → Y ⟶ₕ Y) : Prop where
  live : z.Live s
  has : z.Has p
  error : 0 ≤ θ ∧ θ ≤ s.t * p.log
  legal : Legal f
  add (i j : ℕˢ) : f (i+j) = (f i).comp (f j)
  zero : f 0 = Hom.id Y
  window {i : ℕˢ} : z.d.Mod (z.fare p i) →
    VLWindow s E (f i).range (z.G.res (z.fare p i) - z.G.res θ)
      (z.G.res (z.fare p i) + z.G.res θ)

variable {z : Station} {s : Slot} {p : HPrime} {θ : ℝˢ}
variable {Y : z.H.Obj} {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y}

namespace Params.Live

theorem warm (h : z.Live s) : s.Warm z.d z.G := by trop

theorem inRange (h : z.Live s) : s.InRange z.G := h.warm.inRange

end Params.Live

namespace VLShape

@[trop_trigger VLShape] theorem bounds (h : VLShape z s p θ E f) :
    s.Warm z.d z.G ∧ z.d.Mod p.log ∧ 0 ≤ θ ∧ θ ≤ s.t * p.log := by
  exact ⟨h.live.warm,by trop [h.has],h.error⟩

theorem weaken (h : VLShape z s p θ E f) {θ'}
    (ge : θ ≤ θ') (bound : θ' ≤ s.t * p.log) :
    VLShape z s p θ' E f :=
  { h with
    error := ⟨by trop,bound⟩
    window := fun m => (h.window m).weaken h.live.inRange (by rtrop) (by rtrop) }

theorem roll_le (h : VLShape z s p θ E f) (hot : E.On s.a s.b)
    {i : ℕˢ} (m : z.d.Mod (z.fare p i)) :
    Y.rollIm ((z.G.res (z.fare p i) + z.G.res θ) * s.hrate z.G) ≤ (f i).range := by
  rw [h.live.inRange.hrate]
  exact (h.window m).upper_all hot

theorem roll_half (h : VLShape z s p θ E f) (hot : E.On s.a s.b)
    {i : ℕˢ} (m : z.d.Mod (z.fare p i)) :
    Y.rollIm (z.B/2) ≤ (f i).range :=
  le_trans (Y.rollIm_anti (by rtrop)) (h.roll_le hot m)

end VLShape
end OAI.NumberTheory.RankCircuits.Square
