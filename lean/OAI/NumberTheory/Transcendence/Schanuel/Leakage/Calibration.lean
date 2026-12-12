module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport

/-!
# Calibration for meromorphic frames

Geometry-to-analysis contract for meromorphic frames on an affine
punctured line (assembly node `DiskCalibration`).

To apply, work with one thermal scale, at fixed height parameter H, over one
finite cover A trivializing label monodromy. Specify marked endpoints p,q
in a compact core (tiny neighborhoods of P,Q). To control a jet between
the two points via `Leakage.AnalyticData`, it will suffice to supply
return disks satisfying a boundary-annulus condition, with a test (e.g. a
thermal disk witness) on the corresponding masks. Geometry here means
ordinary holomorphic disks and local flat markings; no disk tree or PDEs.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

open Curves
open Meromorphic (Point)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}

/-- Specifying a lifted disk for Cauchy return. One cloud index. -/
structure Following {Z : Type} (p r : Point A Z) (u : ℂ → ℂ)
    (good : Set Circle) (perm : Circle → Equiv.Perm Z)
    (lift : ℂ → Point A Z) : Prop where
  coord : ∀ t ∈ closedBall (0:ℂ) 1, (lift t).z = u t
  flat : ∀ t ∈ closedBall (0:ℂ) 1, ∀ᶠ t' in 𝓝 t, lift t' = (lift t).move (u t')
  start : lift 0 = r.move (u 0)
  exit : ∀ t ∈ good, lift t = (p.move (u t)).shift (perm t)

variable {ι : Type} {w : ThermalScale ι}

abbrev EndpointFamily (A : Cover L) (V : ThermalReg w) := ∀ i, Point A (V i)

/-- Cauchy return disk, centered at a nominal z near one
endpoint (r = p or q) and with a hole around P. Marking consistency
is checked eventually; exit equations on `m.good` are exact. -/
structure MarkedDisk {V : ThermalReg w} (H : ℝ) (P : ℂ) (p r : EndpointFamily A V)
    (z : ℂ) (m : Mask V) (u : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ u (closedBall 0 1)
  start : u 0 = z
  base : MapsTo u (closedBall 0 1) (Meromorphic.Base L)
  away : ∀ t ∈ closedBall (0:ℂ) 1, exp (-5 * H) ≤ dist (u t) P
  close : ∀ t ∈ m.good, dist (u t) P ≤ exp (-4 * H)
  lifted : ∀ᶠ i in w.U, ∃ l, Following (p i) (r i) u m.good (fun t => m.perm t i) l

/-- Actual cloud endpoints in fixed tight neighborhoods. -/
def NearMarking {V : ThermalReg w} (H : ℝ) (P : ℂ) (p : EndpointFamily A V) : Prop :=
  ∀ᶠ i in w.U, dist (p i).z P ≤ exp (-6 * H)

/-- Endpoint variation. -/
def Drift {V : ThermalReg w} (H : ℝ) (P : ℂ) (p p' : EndpointFamily A V) : Prop :=
  NearMarking H P p' ∧ ∀ᶠ i in w.U, (p i).move (p' i).z = p' i

/-- Geometry-and-test input. Both sources of return disks are
needed; for each, a slim compact family of queried centers suffices.
The mask records boundary label transformations, so thermal tests can
mention it alone and needn't track the lift explicitly. -/
structure Ports {V : ThermalReg w} (H : ℝ) (P Q : ℂ) (p q : EndpointFamily A V)
    (test : Bool → Mask V → Prop) : Prop where
  height : 4 ≤ H
  coreX : Meromorphic.Core L H P
  coreY : Meromorphic.Core L H Q
  nearX : NearMarking H P p
  nearY : NearMarking H Q q
  fromX (z : ℂ) : dist z P ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
    ∃ m u, test false m ∧ MarkedDisk H P p p z m u
  fromY (z : ℂ) : dist z Q ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
    ∃ m u, test true m ∧ MarkedDisk H P p q z m u

/-- Band allowance at endpoints. -/
def BandOK {V : ThermalReg w} (p q : EndpointFamily A V) (band : ∀ i, Band (V i)) : Prop :=
  ∀ᶠ i in w.U, 1 ∈ band i ∧ Meromorphic.Band (p i) (p i) ≤ band i ∧ Meromorphic.Band (p i) (q i) ≤ band i

lemma NearMarking.drift {V : ThermalReg w} {H : ℝ} {P : ℂ} {p : EndpointFamily A V} (h : NearMarking H P p) :
    Drift H P p p :=
  ⟨h, .of_forall fun i => (p i).move_self⟩

/-- Calibration interface constructor. The finite menu is uniform in
mode count, band, and tight endpoint motions. -/
structure DiskCalibration : Prop where
  deck {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}
      {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L} (hA : 0 < A.deg)
      {H : ℝ} {P Q : ℂ} {p q : EndpointFamily A V} {test : Bool → Mask V → Prop}
      (ports : Ports H P Q p q test) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      ∀ (D : ι → ℕ) (band : ∀ i, Band (V i)) (η : ℝ) (p' q' : EndpointFamily A V),
        BandOK p q band → 0 < η → (∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) →
        Drift H P p p' → Drift H Q q q' →
        Nonempty (AnalyticData V D band η H menu
          (fun i => Meromorphic.exactTransport (p' i) (q' i) (D i)))

variable {V : ThermalReg w} {H : ℝ} {P Q : ℂ} {p q : EndpointFamily A V}

lemma nearMarking_of_tendsto (H : ℝ) (h : Tendsto (fun i => (p i).z) w.U (𝓝 P)) :
    NearMarking H P p :=
  (Metric.tendsto_nhds.mp h _ (Real.exp_pos _)).mono fun _ hi => hi.le

lemma bandOK_top (p q : EndpointFamily A V) : BandOK p q (fun _ => ⊤) :=
  .of_forall fun _ => ⟨Submodule.mem_top, le_top, le_top⟩

/-- Specialization without motion. -/
lemma DiskCalibration.deck_fixed (diskCalibration : DiskCalibration) (hA : 0 < A.deg)
    {test : Bool → Mask V → Prop} (ports : Ports H P Q p q test)
    (D : ι → ℕ) (band : ∀ i, Band (V i)) (η : ℝ) (hband : BandOK p q band) (hη : 0 < η)
    (hD : ∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      Nonempty (AnalyticData V D band η H menu (fun i => Meromorphic.exactTransport (p i) (q i) (D i))) := by
  obtain ⟨menu, ok, go⟩ := diskCalibration.deck hA ports
  exact ⟨menu, ok, go D band η p q hband hη hD ports.nearX.drift ports.nearY.drift⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
