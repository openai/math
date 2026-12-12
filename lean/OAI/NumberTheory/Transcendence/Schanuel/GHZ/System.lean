module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
public import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors

/-!
# The GHZ templates interface

Finite-rate templates in the core cells of selected thermal environments.
Temperatures here are in units of `eps`.
`System` is the template theory on the positive half-plane, as used by
the engine and calibration; `Select` the existence claim with local
high-probability tests.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ
open Presentation Circuit ShiftedLattice

variable {ι : Type}

theorem mildPos (W : Env ι) (a : ℝ) :
    W.Mild (fun i => |a * W.eps i| / W.eps i) := by
  simp_rw [abs_mul, abs_of_pos (W.eps_pos _), mul_div_cancel_right₀ _ (W.eps_pos _).ne']
  exact W.mild_const _

/-- XOR shear door. -/
def shear {w : ThermalScale ι} (X : ThermalReg w) (c : ∀ i, Config (X i)) : X ◇ X ⇝ X ◇ X :=
  MatrixIso.perm fun i => (c i).shear

open scoped unitInterval

/-- The template system in the cells. -/
structure System (W : Env ι) [Sound] [HasCellAction] where
  ghz (X : ThermalReg W.thermalScale) (b t : ℝ) : Cell W X

  ghz_zero (X) : ghz X 0 0 = cellO W X

  val_wire {X : ThermalReg W.thermalScale} (hX : X.Warm) (a : ℝ) :
    (ghz X a a).val = (Rep.wire W X _ (mildPos W a)).lat

  balanced_ghz (X) (b t : ℝ) : Balanced (cellO W X) (ghz X b t)

  pack_ghz {X Y : ThermalReg W.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    {b t : ℝ} (h : b ≤ t) :
    ghz X b t ⊠ ghz Y b t = ghz (X ◇ Y) b t

  dist_ghz_sq {X : ThermalReg W.thermalScale} (hX : X.Warm)
    {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') :
    dist (ghz X b t) (ghz X b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2)

  run_ghz {X Y : ThermalReg W.thermalScale} (e : ∀ i, X i ≃ Y i) (hX : X.Warm)
    {b t : ℝ} (h : b ≤ t) :
    run (MatrixIso.perm e) (ghz X b t) = ghz Y b t

  /-- The longer interval controls a permutation on the shorter. -/
  ghz_ctrl {X Y : ThermalReg W.thermalScale} (e : ∀ i, (X i × Y i) ≃ (X i × Y i))
    (he : ∀ i p, (e i p).1 = p.1)
    (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (MatrixIso.perm e) (ghz X a d ⊠ ghz Y b c) = ghz X a d ⊠ ghz Y b c

  /-- A wire allows unitary changes of basis. -/
  ghz_unitary {X : ThermalReg W.thermalScale} (g : X ⇝ X)
    (he : ∀ i, (g.mat i).conjTranspose * g.mat i = 1)
    (hX : X.Warm) (b : ℝ) :
    run g (ghz X b b) = ghz X b b

  unit_ctrl {X Y : ThermalReg W.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (g : X ◇ Y ⇝ X ◇ Y)
    (hu : ∀ i, (g.mat i).conjTranspose * g.mat i = 1)
    (hz : ∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) :
    run g (ghz X a c ⊠ ghz Y b b) = ghz X a c ⊠ ghz Y b b

  call_decay {X : ThermalReg W.thermalScale} (hX : X.Warm)
    {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t')
    {s : ℝ} (hs : 0 ≤ s) :
    call (ghz X b t) (ghz X b' t') s ≤
      let d := dist (ghz X b t) (ghz X b' t')
      2 * d * Real.exp (-s / d)

  shear_chord {X : ThermalReg W.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord (ghz X a a ⊠ ghz X b b)
      (run (shear X c) (ghz X a a ⊠ ghz X b b)) p =
    ghz X a (a + p * (b-a)) ⊠ run (wing X c) (ghz X (b - p * (b-a)) b)

  /-- The underlying prices come from samples. -/
  sampled : ∃ v : Tensor.Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
    ∀ i, ∃ sample : Places.Sample v (W.t i), sample.P = W.price i

def Ready (W : Env ι) : Prop :=
  ∀ [Sound] [HasCellAction], Nonempty (System W)

open Tensor Tensor.Flat Places Filter Topology

/-- The prescription of local high-probability tests.
Passing them ensures applicability of templates in the limit. -/
structure Selection (v : Profile) where
  good (t : ℝ) : Set (Sample v t)
  mass {μ : Law} (h : Source v μ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ b : JointMean μ v t, 1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))
  ready {ι : Type} (W : Env ι) (he : W.t = W.eps) (s : ∀ i, Sample v (W.t i))
    (hs : ∀ i, W.price i = (s i).P) (hg : ∀ᶠ i in (W.U : Filter ι), s i ∈ good (W.t i)) :
    Ready W

/-- Selection assertion for GHZ templates. -/
def Select : Prop :=
  ∀ v : Profile, v.Tight → PeriodRelations.Score.Conic v → Nonempty (Selection v)
