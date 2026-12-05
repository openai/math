module
public import OAI.Yamabe.Surgery.BlockPoint.PantsProducts
public import OAI.Yamabe.Surgery.Pants.GeometryData
public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Surgery.ProductGeometry.ShearData

namespace OAI

/-!
# Seam transitions: definitions

Smooth ambient gluing across the six seams.

On crossing the seam from first-factor to second-factor side we:

1. shear the normal angle by `e.alpha` of the transverse point x,
   compensating symplectically by Hamiltonian flow in x;
2. negate the normal momentum, multiply its angle by minus the sign,
   simultaneously applying a pants symmetry of the matching sign;
3. rotate the transverse collars by the marking corrections.

We write all formulas in ambient open neighborhoods. E.g. the normal
momentum p takes either sign, though a closed block has p ≥ 0.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.BlockPoint
open ProductGeometry

/-- Normal momentum and angle part of the seam symmetry. -/
def mirror (e : Seam) (x : Cyl) : Cyl :=
  (-x.1, (-e.sign) • x.2)

def seamFlip (e : Seam) : CollarProduct → CollarProduct :=
  Prod.map (mirror e) e.iso

def seamFlipInv (e : Seam) : CollarProduct → CollarProduct :=
  Prod.map (mirror e) e.isoInv

/-- Formula in face collar coordinates. Germ near p = 0. -/
def seam (e : Seam) : CollarProduct → CollarProduct :=
  Prod.map id e.rot ∘ seamFlip e ∘ shear Pants.area e.alpha

theorem seam_eq (e : Seam) :
    seam e = Prod.map id e.rot ∘ seamFlip e ∘ shear Pants.area e.alpha := rfl

def seamInv (e : Seam) : CollarProduct → CollarProduct :=
  shear Pants.area (-e.alpha) ∘ seamFlipInv e ∘ Prod.map id e.rotInv

/-- Transition map on ambient blocks. Germ along `firstFace e`. -/
def step (e : Seam) : BlockPoint → BlockPoint :=
  secondMap e.dst ∘ seam e ∘ firstGet e

/-- Inverse transition. Germ along `secondFace e.dst`. -/
def stepInv (e : Seam) : BlockPoint → BlockPoint :=
  firstMap e ∘ seamInv e ∘ secondGet e.dst

end Yamabe.Surgery.BlockPoint

end

end

end OAI
