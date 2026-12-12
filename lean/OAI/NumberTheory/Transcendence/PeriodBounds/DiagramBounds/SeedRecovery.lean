module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FixedRecentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExperimentVertices
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits


@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Filter MeasureTheory
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

structure Study (r : F.SynchronizedShift F.A) where
  X : Type
  L : Type
  H : Type
  [alphabet : Alphabet X]
  [lowFinite : Finite L]
  [lowNonempty : Nonempty L]
  [highFinite : Finite H]
  [highNonempty : Nonempty H]
  partition : X ≃ L × H
  J : ℝ
  J' : ℝ
  mode (n : ℕ) : Safe F.C.mood
  action (n : ℕ) : Torus → TorchScene.Action F n X (mode n)
  seed : Torus → r.G X

attribute [instance] Study.alphabet Study.lowFinite Study.lowNonempty Study.highFinite Study.highNonempty

namespace Study

variable {r : F.SynchronizedShift F.A} (s : Study r)

variable (r) in
abbrev Cast := r.G.Cast F (Dome F.C F.Bin)

abbrev lab (n : ℕ) := TorchScene.screen F n s.X (s.mode n)

def o (n : ℕ) : AuxiliaryCompletion F.C F.Bin (s.lab n) :=
  AuxiliaryCompletion.put F.Bin (TorchScene.o F n (s.mode n))

def edge (n : ℕ) : AuxiliaryCompletion F.C F.Bin (s.lab n) :=
  AuxiliaryCompletion.put F.Bin (TorchScene.edge F n (s.mode n) s.partition s.J s.J')

def value (b : Cast r) (θ : Torus) :=
  (b.act (s.seed θ)).val

def peak (b : Cast r) (θ : Torus) : AuxiliaryCompletion F.C F.Bin (s.lab b.n) :=
  TorchScene.peak F b.n (s.mode b.n) s.partition s.J s.J' (s.value b θ)

def moved (n : ℕ) (θ : Torus) : AuxiliaryCompletion F.C F.Bin (s.lab n) :=
  AuxiliaryCompletion.put F.Bin (TorchScene.moved F n s.partition s.J s.J' (s.action n θ))

def throw (n : ℕ) (t : ℝ) : AuxiliaryCompletion F.C F.Bin (s.lab n) :=
  AuxiliaryCompletion.put F.Bin (TorchScene.edge F n (s.mode n) s.partition (s.J/t) (s.J'/t))

def recoup (n : ℕ) (θ : Torus) (t : unitInterval) : AuxiliaryCompletion F.C F.Bin (s.lab n) :=
  AuxiliaryCompletion.put F.Bin (TorchScene.recoup F n s.partition s.J s.J' (s.action n θ) t)

/-- Measures in macro units at replica exponent n. -/
def amp (n : ℕ) : ℝ :=
  TorchScene.amp F n s.partition s.J s.J' / uMac F.k n

def radial (b : Cast r) (θ : Torus) : ℝ :=
  dist (s.value b θ) (AuxiliaryCompletion.o F.C F.Bin _) / uMac F.k b.n

def diag (n : ℕ) (θ : Torus) : ℝ :=
  TorchScene.diagonal F n s.partition s.J s.J' (s.action n θ) / uMac F.k n

def fee (b : Cast r) (θ : Torus) (t : unitInterval) : ℝ :=
  dist (s.peak b θ) (s.recoup b.n θ t) / uMac F.k b.n

lemma amp_eq (n) : s.amp n = dist (s.o n) (s.edge n) / uMac F.k n := by
  simp only [amp, o, edge]
  rw [AuxiliaryCompletion.dist_put, TorchScene.dist_oe]

lemma radial_eq (b) (θ) : s.radial b θ =
    dist (s.peak b θ) (s.edge b.n) / uMac F.k b.n := by
  rw [radial, peak, edge, TorchScene.dist_peak_edge]

lemma diag_eq (n) (θ) : s.diag n θ =
    dist (s.edge n) (s.moved n θ) / uMac F.k n := by
  rw [diag, edge, moved, AuxiliaryCompletion.dist_put]
  rfl

lemma amp_nonneg (hk : 1 < F.k) (n : ℕ) : 0 ≤ s.amp n := by
  rw [amp_eq]
  exact div_nonneg dist_nonneg (uMac_pos hk n).le

/-- Calibration in the peak geometry, in fact in distance. -/
structure Steady (δ : ℝ) (b : Cast r) (θ : Torus) : Prop where
  profile : |s.radial b θ - s.amp b.n| ≤ δ
  action : ∃ U : AdmissibleGate (s.lab b.n) (s.lab b.n),
    U.mat = (s.action b.n θ).mat ∧
    s.moved b.n θ = run U (s.edge b.n) ∧
    dist (s.o b.n) (run U (s.o b.n)) ≤ δ * uMac F.k b.n ∧
    dist (s.peak b θ) (run U (s.peak b θ)) ≤ δ * uMac F.k b.n

structure Scored (δ : ℝ) (b : Cast r) (θ : Torus) : Prop extends s.Steady δ b θ where
  profile_sq : |s.radial b θ ^ 2 - s.amp b.n ^ 2| ≤ δ
  side_o : |(dist (s.o b.n) (s.moved b.n θ) / uMac F.k b.n)^2 - s.amp b.n ^ 2| ≤ δ
  side_p : |(dist (s.peak b θ) (s.moved b.n θ) / uMac F.k b.n)^2 - s.radial b θ ^ 2| ≤ δ
  recover_long (t : unitInterval) (ht : 0 < (t : ℝ)) :
    s.fee b θ t ^ 2 ≤ s.radial b θ ^ 2 + (1-(t:ℝ))^2*s.amp b.n^2
      - (1-(t:ℝ))*s.diag b.n θ ^ 2 + δ
  recover (t : unitInterval) (ht : 0 < (t : ℝ)) :
    s.fee b θ t ^ 2 ≤ ((t:ℝ)*s.amp b.n)^2 +
      (1-(t:ℝ))*gap (s.amp b.n) (s.diag b.n) θ + δ

structure MeshScale : Prop where
  amp (n) : s.amp n ^ 2 = (s.J^2 * width s.L + s.J'^2 * width s.H) / Real.log F.k
  right (b : Cast r) (θ) :
    dist (s.o b.n) (s.peak b θ)^2 =
      dist (s.o b.n) (s.edge b.n)^2 + dist (s.peak b θ) (s.edge b.n)^2

/-- Successful recovery study. Scored eventually for any prescribed phase
(can combine any finite set). The net can also be taken arbitrarily fine,
jointly for finitely many studies by taking a common radius.
V will include Places and real conditional exits. -/
structure Bright (V : Set (Measure Circle)) (A δ : ℝ) : Prop where
  amp (n : ℕ) : s.amp n ≤ A
  ruler : s.MeshScale
  local_score (θ : Torus) : ∀ᶠ b in r.season.L, s.Scored δ b θ
  even (ε : ℝ) (pos : 0 < ε) :
    ∃ d > 0, ∀ n θ θ', dist θ θ' ≤ d →
      |s.diag n θ ^ 2 - s.diag n θ' ^ 2| ≤ ε
  mesh :
    ∃ d > 0, ∀ m, Net m d →
      ∀ᶠ b in r.season.L,
        Settlement m V (s.amp b.n) (s.diag b.n) δ ∧
        (∀ t : unitInterval, 0 < (t : ℝ) →
          MeshError m t (s.amp b.n) (fun θ => s.fee b θ t) δ)

end Study
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
