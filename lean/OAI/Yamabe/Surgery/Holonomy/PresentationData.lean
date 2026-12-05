module

public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Surgery.DiscreteConnection.HorizontalSections
public import OAI.Yamabe.Surgery.Holonomy.PathWeights
public import OAI.Yamabe.Surgery.Holonomy.Exterior

namespace OAI

/-!
# Hexagon frame path presentation

This is the horizontal-section data used to verify all exterior word relations.
* `cc` lives on a corner sector, with BOTH angular coordinates lifted.
* `cf` lives on a lifted cuff chart times a front hexagon;
  `fc`, in the other order.
These frames parallelize the exterior flat local system, transforming under
periods by the cuff weights. They agree at front angles. And across a seam,
in the collar of a corner, a specific constant transition relates the two `cc`s.

See `OAI.Yamabe.Surgery.Holonomy.Presentation` for existence.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Surgery.Holonomy

open DiscreteConnection Pants Set
open Seam (rotLo)

/-! ## Domains and coordinates -/

/-- Cuff momentum/angle valid inside a block. -/
def strip : Set (ℝ × ℝ) := {x | x.1 ∈ Ico 0 Klein.width}

def front : Set Pants := Pants.core ∩ side false

def cornerMap (s : Sector) (x : (ℝ × ℝ) × ℝ × ℝ) : blockManifold :=
  blockMap (BlockPoint.sectorMap s ((x.1.1, x.1.2), x.2.1, x.2.2))

def firstCollarMap (e : Seam) (x : (ℝ × ℝ) × Pants) : blockManifold :=
  blockMap (BlockPoint.firstMap e ((x.1.1, x.1.2), x.2))

def secondCollarMap (e : Seam) (x : Pants × (ℝ × ℝ)) : blockManifold :=
  blockMap (BlockPoint.secondMap e ((x.2.1, x.2.2), x.1))

def cornerDomain (S : Set blockManifold) (s : Sector) : Set ((ℝ × ℝ) × ℝ × ℝ) :=
  strip ×ˢ strip ∩ cornerMap s ⁻¹' S

def firstCollarDomain (S : Set blockManifold) (e : Seam) : Set ((ℝ × ℝ) × Pants) :=
  strip ×ˢ front ∩ firstCollarMap e ⁻¹' S

def secondCollarDomain (S : Set blockManifold) (e : Seam) : Set (Pants × (ℝ × ℝ)) :=
  front ×ˢ strip ∩ secondCollarMap e ⁻¹' S

/-- Lifted coordinates on the target face; source coordinates
`((0,a), q,b)`, with q sufficiently small. -/
def arrival (s : Sector) (a q b : ℝ) : (ℝ × ℝ) × ℝ × ℝ :=
  ((q, s.edge.sign * b),
   0, -(s.edge.sign : ℝ) * (a + s.edge.twist s.cuff * b) + s.edge.shift s.cuff)

/-! ## PathRelations -/

structure PathRelations {G : Type} [Group G] (A : blockManifold → blockManifold → G)
    (S : Set blockManifold)
    extends Weights G where
  cornerSection : Sector → ((ℝ × ℝ) × ℝ × ℝ) → G
  firstSection : Seam → ((ℝ × ℝ) × Pants) → G
  secondSection : Seam → (Pants × (ℝ × ℝ)) → G
  cornerSection_hor (s) : Horizontal (pull A (cornerMap s)) (cornerDomain S s) (cornerSection s)
  firstSection_hor (e) : Horizontal (pull A (firstCollarMap e)) (firstCollarDomain S e) (firstSection e)
  secondSection_hor (e) : Horizontal (pull A (secondCollarMap e)) (secondCollarDomain S e) (secondSection e)
  cornerSection_period (s : Sector) (p a q b : ℝ) (m n : ℤ) :
    cornerSection s ((p, a+m), q, b+n) =
      first s.edge ^ m * second ⟨s.edge.block, s.cuff⟩ ^ n * cornerSection s ((p,a), q,b)
  cornerSection_eq_firstSection (s : Sector) (x y : ℝ × ℝ) :
    |y.2 + mark s.cuff| ≤ 1/4 →
    cornerSection s (x,y) = firstSection s.edge (x, cuffL s.cuff y)
  cornerSection_eq_secondSection (s : Sector) (x y : ℝ × ℝ) :
    |x.2 + mark s.edge.cuff| ≤ 1/4 →
    cornerSection s (x,y) = secondSection ⟨s.edge.block, s.cuff⟩ (cuffL s.edge.cuff x, y)
  cornerSection_arrival (s : Sector) (a q b : ℝ) :
    q ∈ Icc 0 rotLo →
    cornerMap s ((0,a), q,b) = cornerMap s.next (arrival s a q b)
  cornerSection_mem (s : Sector) (a q b : ℝ) :
    q ∈ Ioc 0 rotLo → (slit s = true → |b| < 1/2) →
    cornerMap s ((0,a), q,b) ∈ S
  cornerSection_jump (s : Sector) (a q b : ℝ) :
    q ∈ Icc 0 rotLo → (slit s = true → |b| < 1/2) →
    cornerMap s ((0,a), q,b) ∈ S →
    cornerSection s ((0,a), q,b) = toWeights.jump s * cornerSection s.next (arrival s a q b)
  solve : (∀ e, first e = 1) → (∀ e, second e = 1) → (∀ e, seam e = 1) →
    ∃ p, Horizontal A S p

end Yamabe.Surgery.Holonomy

end

end

end OAI
