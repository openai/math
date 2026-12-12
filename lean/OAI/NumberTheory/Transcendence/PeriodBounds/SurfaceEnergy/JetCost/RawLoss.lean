module

public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Interpolation

/-!
# Raw leaks; venues

Definitions and ambient instances, for *Arithmetic estimates* C.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology

variable {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}

/-! ## Stable interpolation

Using PeriodRelations: `Disk.Construct`. Open namespace `JetCost` for ambient interpolation
on the stabilization of `Cell W`, in any `W` (no `AtHeat`). As in that
construction, assume the five classes

    [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]

Don't combine with assumptions enabling a second interpolation instance,
in particular avoid having `[HasSystem]` together with `[AtHeat W]`.
-/

variable [Sound]

section
variable [HasCellAction] [Stabilize.{1,1}]

/-- Predicate for raw families arising from interpolation disks. -/
def Bright (x : Menu W.U → Cell W X) : Prop :=
  Full (fun m => Stable.pure (x m))

variable [HasInterchange] [Window.Supports]

scoped instance : WSpace (Stable (Cell W) X) :=
  letI : Seeds W := seeds
  ripe.choose X

scoped instance : Ripe W :=
  letI : Seeds W := seeds
  ripe.choose_spec

scoped instance : DiskSpace (Stable (Cell W) X) := diskSpace
scoped instance : WOrder (Stable (Cell W) X) := wOrder
scoped instance : PreservesInterpolation (Stable (Cell W)) := wet
scoped instance : Gauge (Stable (Cell W)) := gauge

/-- A space where interpolation is visible in bounded raw states
(`R ≥ 0`, typically). -/
structure Venue {Z : Type*} [MetricSpace Z] [WSpace Z]
    (loc : Z → Cell W X) (R : ℝ) : Prop where
  isometry : Isometry loc
  wMap : WMap (fun z => Stable.pure (loc z))
  strip (z : Z) : Strip (loc z) (cellO W X) R

theorem Venue.bright {Z : Type*} [MetricSpace Z] [WSpace Z] {loc : Z → Cell W X}
    {R : ℝ} (h : Venue loc R) (u : C(Circle, Z)) :
    Bright (fun m => loc (plate (wCenter u) u m)) := by
  let v : C(Circle, Stable (Cell W) X) := ⟨_, h.wMap.continuous.comp u.continuous⟩
  refine (full_center v).congr ?_
  rintro (_ | _)
  · exact (h.wMap.map u v (fun _ => rfl)).symm
  · rfl

end

/-! ## Raw leaks

Ops and laws are intended for comparable registers, matrices of at most
exponential size: see `Easy`. For weights normalize by a bulk not
asymptotically smaller than the registers.
-/

section
variable {w : ThermalScale ι}

abbrev PMat (Y X : ThermalReg w) := Mats Y.toFrame X.toFrame

structure Easy (X Y : ThermalReg w) (M : PMat Y X) : Prop where
  peer : ComparableDims w X Y
  exists_fare : ∃ r, Fare w M r

end

def mass (d : Bulk ι) (x : Cell W X) : ℝ := W.ratio X.bulk d * vol x

/-- Overflow; padded image. -/
def spill (x : Cell W X) (y : Cell W Y) (M : PMat Y X) : Cell W Y :=
  Classical.epsilon fun z => ∀ h : ComparableDims W.thermalScale X Y,
    z.val = (x.val.rescale h.fits).merge y.val M

/-- Cut down source to have image in target. -/
def crop (x : Cell W X) (y : Cell W Y) (M : PMat Y X) : Cell W X :=
  Classical.epsilon fun z => ∀ h : ComparableDims W.thermalScale X Y,
    z.val = x.val.guardAlong (y.val.rescale h.back) M

/-- Leak; normalized by target dimension (it is a volume difference
at the target). Use `dLeak` for any fixed normalization. -/
def leak (x : Cell W X) (y : Cell W Y) (M : PMat Y X) : ℝ :=
  vol (spill x y M) - vol y

def dLeak (d : Bulk ι) (x : Cell W X) (y : Cell W Y) (M : PMat Y X) : ℝ :=
  W.ratio Y.bulk d * leak x y M

/-! Convenient totalizations of existing operations (no proof argument). -/

/-- Pushforward (when defined). -/
def project (Y : ThermalReg W.thermalScale) (x : Cell W X) (M : PMat Y X) : Cell W Y :=
  Classical.epsilon fun y => Pushes x y M

/-- Pullback (when defined). -/
def screen (X : ThermalReg W.thermalScale) (y : Cell W Y) (M : PMat Y X) : Cell W X :=
  Classical.epsilon fun x => Pulls x y M

lemma project_eq {x : Cell W X} {y : Cell W Y} {M : PMat Y X}
    (h : Pushes x y M) : project Y x M = y :=
  (Classical.epsilon_spec (p := fun z => Pushes x z M) ⟨_, h⟩).unique h

lemma screen_eq {x : Cell W X} {y : Cell W Y} {M : PMat Y X}
    (h : Pulls x y M) : screen X y M = x :=
  (Classical.epsilon_spec (p := fun z => Pulls z y M) ⟨_, h⟩).unique h

lemma pushes_project {M : PMat Y X} {r : ℝ} (h : BoundedSurj W.thermalScale X Y M r)
    (x : Cell W X) : Pushes x (project Y x M) M :=
  Classical.epsilon_spec (p := fun z => Pushes x z M) ⟨_, h.pushes x⟩

lemma pulls_screen {M : PMat Y X} {r : ℝ} (h : BoundedInj W.thermalScale X Y M r)
    (y : Cell W Y) : Pulls (screen X y M) y M :=
  Classical.epsilon_spec (p := fun z => Pulls z y M) ⟨_, h.pulls y⟩

open Classical in
/-- Binary direct sum. -/
def spliceTwo (x : Cell W X) (y : Cell W Y) : Cell W (X.combine Y) :=
  if p : ComparableDims W.thermalScale X Y then x.plus y p else cellO W _

lemma spliceTwo_eq (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) :
    spliceTwo x y = x.plus y p := dite_eq_left p

/-! ## Finite direct sums -/

open scoped Matrix

structure Cleave {w : ThermalScale ι} {J : Type} [Fintype J]
    (Y : ThermalReg w) (X : J → ThermalReg w)
    (m : ∀ j, PMat Y (X j)) : Prop where
  peer (j) : ComparableDims w (X j) Y
  iso (j i) : (m j i)ᴴ * m j i = 1
  ortho {j k} (ne : j ≠ k) (i) : (m j i)ᴴ * m k i = 0
  sum (i) : ∑ j, m j i * (m j i)ᴴ = 1

section
variable {J : Type} [Fintype J] {X : J → ThermalReg W.thermalScale}

/-- Specification of direct sum along an orthogonal decomposition. -/
structure Splice (y : Cell W Y) (x : ∀ j, Cell W (X j)) (m : ∀ j, PMat Y (X j)) : Prop where
  cleave : Cleave Y X m
  left (j) : Sends (x j) y (m j)
  right (j) : Sends y (x j) (fun i => (m j i)ᴴ)

/-- Direct sum along `m`. -/
def splice (Y : ThermalReg W.thermalScale) (x : ∀ j, Cell W (X j)) (m : ∀ j, PMat Y (X j)) :
    Cell W Y := Classical.epsilon fun y => Splice y x m

end

/-- `X` mailboxes times `J` holes times `D` modes. -/
abbrev reel {w : ThermalScale ι} (X D : ThermalReg w) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    ThermalReg w :=
  X ◇ (ThermalReg.const w J ◇ D)

section
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Inclusion of block j. -/
def striplet {w : ThermalScale ι} (X D : ThermalReg w) (j : J) :
    PMat (reel X D J) (X ◇ D) :=
  fun _ => (probe (fun p => (p.1, j, p.2)))ᴴ

/-- Direct sum of `x j`, each amplified by origin on `D`. -/
def film [HasCellAction] (D : ThermalReg W.thermalScale) (x : J → Cell W X) : Cell W (reel X D J) :=
  splice (reel X D J) (X := fun _ : J => X ◇ D) (fun j => x j ⊠ cellO W D) (striplet X D)

end

/-! ## Stable leakage -/

section
open scoped Kronecker

variable [HasCellAction] [Stabilize.{1,1}]

abbrev sOrigin (W : Env ι) (D : ThermalReg W.thermalScale) := Stable.pure (cellO W D)

/-- Raw state representing after padding at origin. -/
def Seat (D : ThermalReg W.thermalScale) (x : Stable (Cell W) X) (x' : Cell W (X ◇ D)) : Prop :=
  Stable.pure x' = x ⊠ sOrigin W D

def HasRawLift (D : ThermalReg W.thermalScale) (x : Stable (Cell W) X) : Prop :=
  ∃ x', Seat D x x'

/-- Representable after padding at origin. -/
def Ample (x : Stable (Cell W) X) : Prop :=
  ∃ D : ThermalReg W.thermalScale, HasRawLift D x

/-- Leak on ample states, normalized per target. Use on easy matrices. -/
def sLeak (x : Stable (Cell W) X) (y : Stable (Cell W) Y) (M : PMat Y X) : ℝ :=
  Classical.epsilon fun c => ∃ (D : ThermalReg W.thermalScale)
    (x' : Cell W (X ◇ D)) (y' : Cell W (Y ◇ D)),
    Seat D x x' ∧ Seat D y y' ∧ leak x' y' (fun i => M i ⊗ₖ (1 : Matrix (D i) (D i) ℂ)) = c

/-- Leak on ample states, specified normalization. -/
def wideLeak (d : Bulk ι) (x : Stable (Cell W) X) (y : Stable (Cell W) Y)
    (M : PMat Y X) : ℝ :=
  W.ratio Y.bulk d * sLeak x y M

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
