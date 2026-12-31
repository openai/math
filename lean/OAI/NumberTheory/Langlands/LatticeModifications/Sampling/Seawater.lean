module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.HingeBrackish
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ledger

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
@[expose] public noncomputable section

open AG Space Wall Brackish

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}

def ticketWeight (ω : Brine D) (p : PlaqueRoot D.plaques) : ENNReal :=
  ω.val (D.plaques.extend p.S) / R.Haar (p.K : Set _)

/-- Integrability on a selection, or on a step of its Hasse cutting system:
all marked-fiber events have finite charge. -/
def MildOn {Y : Special O} (r : Reading D O) (ω : Brine D) (s : Y.gd.Pixel) : Prop :=
  ∀ x : RootPt Y (baseAlg R.k), point x.pt ⊥ ∈ s.set → ω.val (x.event r) ≠ ⊤

def Patency {Y : Special O} {s : Y.gd.Pixel} {d : ℕ}
    (r : Reading D O) (H : Hasse s d) : Prop :=
  ∀ ω : Brine D, MildOn r ω (H.step d) → MildOn r ω s

variable [NeZero O.level] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
  {r : Reading D O} {d : ℕ} {H : Hasse s d}

def Ledger.total (k : Ledger H r) (ω : Brine D) : ENNReal :=
  ENNReal.ofReal H.q ^ d * ∑ i, ticketWeight ω (k.ticket i) * ENNReal.ofReal (k.mult i)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
