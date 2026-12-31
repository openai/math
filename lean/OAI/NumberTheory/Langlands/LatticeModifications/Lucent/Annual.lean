module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Mix.MixPic
public import OAI.NumberTheory.Langlands.LatticeModifications.AerialOuter
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Chart

/-!
# Annual archive

Packs separate pages at a finite family of racks each year. Combines those
packs at the year limit into a single picture of the whole depot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Crystal

universe u
variable {I : Type u} {J : Type} {U : UFrame I} {V : UFrame J}

/-- Year archive carrier settings. -/
structure Annual (U : UFrame I) (V : UFrame J) (_P : Depot J) (C : I → Ac.{0}) where
  stripe : J → Sound U
  meter : Sound (V.prod U)
  mix : Sound.Mix (Fuses.prod V U) stripe meter
  bus : J → ∀ i, C i

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {P : Depot J}

namespace Annual
variable (A : Annual U V P C)

abbrev box (j i) := Diagonal.carrier (P.racks j) (A.bus j i)
abbrev boxes := fun p : J × I => A.box p.1 p.2
abbrev base := A.meter.base A.boxes

variable [∀ i, Tau (C i)]

abbrev Page (j) := (A.stripe j).Pic (A.bus j)
abbrev Pages := ∀ j, P.racks j → A.Page j
abbrev packed := A.meter.Pic A.boxes

/-- Pages represent the packed cut. -/
def Files (pages : A.Pages) (album : A.packed) :=
  ∀ raw : ∀ j, P.racks j → ∀ i, Sb (A.bus j i),
    (∀ᶠ j in V.f, ∀ r, (A.stripe j).Shows (raw j r) (pages j r)) →
    A.meter.Shows (fun p => Sb.prodPi (fun r => raw p.1 r p.2)) album

abbrev Shelf (ι F : Type) := ∀ j, P.racks j → Chart ι F (A.Page j)

variable {ι F : Type}

/-- The packed chart read on every pose in the indicated region. -/
def Binds (K : Set (ι → ℝ)) (pages : A.Shelf ι F) (D : Chart ι F A.packed) :=
  ∀ z ∈ K, ∀ s h, A.Files (fun j r => pages j r s z h) (D s z h)

end Annual

variable [∀ i, TauDepth (C i)]

/-- Constant aerial for ordinary (Era) year packing. -/
def ordinary (V : UFrame J) (P : Depot J) (v : Viewport U) (X : Aerial C) :
    Annual U V P C where
  stripe _ := X.sound v
  meter := (X.outer V).sound (v.outer V)
  mix := X.mix V v
  bus _ := X.bus v

variable (V)

def stretched (P : Depot J) (v : Viewport U) (X : J → Aerial C)
    (width unit : J → ℝ) (hw : ∀ j, 0 < width j) (hu : ∀ j, 0 < unit j) :
    Annual U V P C where
  stripe j := (X j).sound v
  meter :=
    { width := fun p => v.width p.2 * width p.1
      unit := fun p => (X p.1).unit p.2 * unit p.1
      width_pos := fun _ => mul_pos (v.width_pos _) (hw _)
      unit_pos := fun _ => mul_pos ((X _).unit_pos _) (hu _) }
  mix :=
    { stride := width
      par := fun j => width j * unit j
      stride_pos := hw
      par_pos := fun _ => mul_pos (hw _) (hu _)
      width := fun _ => rfl
      scale := fun _ => mul_mul_mul_comm .. }
  bus j := (X j).bus v

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
