module

public import OAI.Yamabe.Surgery.BlockLabels

namespace OAI

/-!
# The combinatorial data of a flat-system path presentation

`Weights` labels cuffs and seams by group elements, with the block relations.
`jump` gives the left multiplier across a seam, with the correction in one
sector as in the manuscript.
-/

@[expose] public section

namespace Yamabe.Surgery.Holonomy

/-- Should a jump rule be restricted to |base angle| < 1/2? These
are the crossings out of a sector where the drilling arc makes a slit. -/
def slit (s : Sector) : Bool :=
  (decide (s.edge = ⟨false,0⟩) && decide (s.edge.perm s.cuff ≠ 0)) ||
  (decide (s.edge = ⟨true,0⟩) && decide (s.cuff ≠ 0))

/-- Both exceptional sectors are those whose cuff indices are both 2. -/
def ordinary (s : Sector) : Bool :=
  decide (s.edge.cuff ≠ 2 ∨ s.cuff ≠ 2)

structure Weights (G : Type) [Group G] where
  first : Seam → G
  second : Seam → G
  seam : Seam → G
  first_mul (b) : first ⟨b,0⟩ * first ⟨b,1⟩ * first ⟨b,2⟩ = 1
  second_mul (b) : second ⟨b,0⟩ * second ⟨b,1⟩ * second ⟨b,2⟩ = 1
  commute (b i j) :
    first ⟨b,i⟩ * second ⟨b,j⟩ = second ⟨b,j⟩ * first ⟨b,i⟩
  tree : seam ⟨false,1⟩ = 1

def Weights.jump {G : Type} [Group G] (w : Weights G) (s : Sector) : G :=
  w.seam s.edge * if s = ⟨⟨false,1⟩,1⟩ then w.first ⟨true,1⟩ else 1

end Yamabe.Surgery.Holonomy

end

end OAI
