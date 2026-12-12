module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Probes
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Panels

/-!
# Twins and mean agreement

Interface of the repeated-axis argument for exactness of
the metric after warming and selection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat Places ShiftedLattice

variable {ι : Type} {s : Season ι} {v : Profile}
variable {X : ThermalReg s.thermalScale}

/-- Bins for switches on the base season. -/
structure Board (p q : Series s X) where
  bin : ∀ i, Bin (p.tile i).gen.portLayout (q.tile i).gen.portLayout
  rad : s.Mild (fun i => (bin i).dst.rad / s.eps i)

namespace Board
variable {p q : Series s X} (b : Board p q)

def ice (v : Profile) (r : ℝ) (i : ι) : ℝ :=
  (b.bin i).ice (p.tile i) (q.tile i) r v (s.side i)

def heat (r : ℝ) (i : ι) (u : Sample v (s.eps i)) : ℝ :=
  (b.bin i).heat (p.tile i) (q.tile i) r ⟨_, u.P, s.side i⟩

@[implicit_reducible] def std (p q : Series s X)
    (y : ι → ℝ) (hy : s.Mild (fun i => |y i| / s.eps i)) : Board p q where
  bin i := Bin.std _ _ (y i)
  rad := by
    refine ((p.rad.max q.rad).max hy).of_le (fun i => ?_)
    rw [max_div_div_right (s.eps_pos i).le, max_div_div_right (s.eps_pos i).le]
    exact div_le_div_of_nonneg_right (Bin.rad_std ..) (s.eps_pos i).le

@[implicit_reducible] def box (p q : Series s X) : Board p q :=
  std p q (fun _ => 0) (by simpa using s.mild_const 0)

end Board

/-- Signed probe error. -/
def axialError {t : ℝ} (u : Sample v t) (side : Side)
    {X : Type} [Fintype X] [Nonempty X] (c : Config X) (x y y' r : ℝ) : ℝ :=
  let p := Tile.signed c (x * t) (y * t)
  let q := Tile.signed c (x * t) (y' * t)
  p.ice q 0 r v side - p.heat q 0 r ⟨_, u.P, side⟩

section
variable [Sound] [Frames] [HasCellAction]

/-- Shorthand using figures. -/
abbrev Panel (p q : Figure s X) := Board p.toSeries q.toSeries

/-- A cold model and its comparison with every sampled model. -/
structure Twin (v : Profile) (s : Season ι) where
  cold : Model s
  basic_cold : Basic cold
  ridge : Ridge cold
  basic_warm (a : Batch s v) : Basic (s.warm a)
  contract_call (a : Batch s v) {X : ThermalReg s.thermalScale} (p q : Figure s X) :
    call (p.pt (s.warm a)) (q.pt (s.warm a)) ≤ call (p.pt cold) (q.pt cold)
  cold_calls {X : ThermalReg s.thermalScale} (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (b.ice v r) s.U (𝓝 (call (p.pt cold) (q.pt cold) r))
  warm_calls (a : Batch s v) {X : ThermalReg s.thermalScale} (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (fun i => b.heat r i (a i)) s.U (𝓝 (call (p.pt (s.warm a)) (q.pt (s.warm a)) r))

namespace Twin
variable (t : Twin v s)

lemma contracts (a : Batch s v) : DistanceContracts t.cold (s.warm a) :=
  fun p q => dist_le_of_call (t.contract_call a p q) (t.contract_call a q p)

lemma detects (a : Batch s v)
    (hX : X.Warm) (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    let p := Figure.signed hX c x y
    let q := Figure.signed hX c x y'
    Tendsto (fun i => axialError (a i) (s.side i) (c i) x y y' r) s.U (𝓝 (
      call (p.pt t.cold) (q.pt t.cold) r -
      call (p.pt (s.warm a)) (q.pt (s.warm a)) r)) :=
  by intro p q; exact (t.cold_calls p q (.box ..) r).sub (t.warm_calls a p q (.box ..) r)

end Twin
end

/-- Mean agreement after the repeated-axis comparison.
Only the two orientations of an axial query are tested. -/
class Agreement : Prop where
  agrees [Sound] [Frames] [HasCellAction] {ι : Type} {s : Season ι} {v : Profile}
    (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    (t : Twin v s) {μ : ι → Law} (b : ∀ i, JointMean (μ i) v (s.eps i))
    {X : ThermalReg s.thermalScale} (hX : X.Warm)
    (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    Tendsto (fun i => (b i).arch fun u => min 1 |axialError u (s.side i) (c i) x y y' r|)
      s.U (𝓝 0)

section
variable [Sound] [Frames] [HasCellAction] [Agreement]

def gaugeOfTwin (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    (t : ∀ {ι : Type} (s : Season ι), Twin v s) : Gauge v where
  cold s := (t s).cold
  basic_cold s := (t s).basic_cold
  ridge s := (t s).ridge
  basic_warm s := (t s).basic_warm
  contracts s := (t s).contracts
  error u side := axialError u side
  detects s a := (t s).detects a
  agrees s := Agreement.agrees hv hc (t s)
