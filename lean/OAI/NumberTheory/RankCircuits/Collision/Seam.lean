/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Desk
public import OAI.NumberTheory.RankCircuits.Collision.Fleet
public import OAI.NumberTheory.RankCircuits.Echo.Diagnostic
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Routes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


open SQ Eng

variable {I E : Type}

namespace Assembly.Layout

variable (L : Layout I E)

def echoPrime : HPrime := std L.ret.p

def blur (z : Archive) : ℝˢ := std (8 * L.ret.error L.d z.E.θ)

-- convenient version of parameters
abbrev side (L : Layout I E) (F : Cab z) (j : L.d.Run) (ε : ℝˢ) (χ : Window.Color) (i : I × Bool) :
    Square.Prism.Side z.main :=
  ⟨_,(L.board z j ε).d i,L.center F j ε i,L.ideals F j ε χ i⟩

end Assembly.Layout

namespace Collision

variable {F} {ξ ε : ℝˢ}

/-- Multi-purpose collision result. Reward for main register, and echo for that register. -/
structure Dividend (R : Compass F ξ ε) (L : Layout I E)
    (j : L.d.Run) (χ : Window.Color) : Prop where
  reward [Fintype E] : ∃ routes : (L.board z j ε).Routes z.torque E,
    std (L.d.load j ^ 2 * L.reward R.tracks χ) ≤ₐ[2]
      (routes.reward (L.center F j ε) (L.ideals F j ε χ)).val / ε ^ 2
  echo (i : I) : Square.Prism.Demonstrated L.echoPrime (QS 30000)
    (L.side F j ε χ (i,true)) (L.side F j ε χ (i,false))
    ε ξ (L.blur z)



/-- Collision seam. -/
def Rich (R : Compass F ξ ε) :=
  ∀ {I E : Type} (L : Layout I E) (j : L.d.Run) (χ : Window.Color),
    L.Legal (airspace z) → Allowed z χ → (L.d.rank = true → χ = Window.clear) →
    Dividend R L j χ

end Collision
end OAI.NumberTheory.RankCircuits
