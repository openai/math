module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.LaurentApproximations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LocalMarkovBounds

/-!
# Common cost bounds for Laurent operators

A prescribed approximant can satisfy the cost bounds at both places using the common-stage average and the avoidance condition.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice

variable {p : ℕ} [Fact p.Prime]
variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
variable {X : Rack}

abbrev FixedLaurentProgram (X : Rack) :=
  ∀ n b, Matrix (X n b) (X n b) (Laurent Key)

def FixedLaurentProgram.HasUniformCost (j : CalibrationProblem p) (f : SelectedScales j.plan) (A : FixedLaurentProgram X) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    Laurent.Paid (j.plan.μ (f.n i)) (j.common ε (f.n i) b) (A (f.n i) b)

abbrev FixedLaurentProgram.recipe (A : FixedLaurentProgram X) (p : ℕ) [Fact p.Prime] (a : Bool) : Recipe p a X :=
  fun n b _ => A n b

section Gate

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def seedMap : Pairing.PolyGate Y →* (Matrix Y Y (Laurent Key))ˣ :=
  Units.map (Laurent.poly Key.seed).mapMatrix.toMonoidHom

lemma ArchimedeanPhases.run_seed (s : ArchimedeanPhases j f w) (i : f.I) (b : ℕ) (g : Pairing.PolyGate Y) :
    Laurent.run (Sampling.arch j f i b) (s.z i b) (seedMap g).val =
      MatrixHeight.run (f.σ i () b) (Phase.z (w.S (f.n i)) (s.θ i b)) g.val :=
  s.run_poly ..

lemma PairedEvaluations.run_seed [HasFullValueGroup] {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s)
    (i : f.I) (b : ℕ) (g : Pairing.PolyGate Y) (a : Bool) :
    Laurent.run (d.lamp.π i b) (d.point a i b) (seedMap g).val =
      Laurent.run (d.lamp.π i b) (d.lamp.y i b) (seedMap g).val := by
  ext
  change Laurent.eval _ _ (Laurent.poly Key.seed _) = Laurent.eval _ _ (Laurent.poly Key.seed _)
  rw [Laurent.eval_poly, Laurent.eval_poly, d.point_seed]

def fixedSeedProgram (g : Pairing.Program X) : FixedLaurentProgram X :=
  fun n b => (seedMap (g n b)).val

lemma common_seed (f : SelectedScales j.plan) {g : Pairing.Program X} (h : Pairing.Usable w X g) :
    FixedLaurentProgram.HasUniformCost j f (fixedSeedProgram g) := by
  obtain ⟨_,_,_,cheap,pay⟩ := h
  intro ε hε
  filter_upwards [f.eventually (j.cheap_common cheap hε),f.eventually pay] with i hi pi
  filter_upwards [hi,pi] with b hb pb
  exact (Laurent.Paid.poly pb.1 _).mono hb

end Gate

namespace PairedEvaluations

variable [HasFullValueGroup] {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w}
variable (d : PairedEvaluations u s)

lemma legal_common (a : Bool) {A : FixedLaurentProgram X} (h : A.HasUniformCost j f) :
    d.Legal (A.recipe p a) where
  paid ε hε := (h ε hε).mono fun _ hi => hi.mono fun _ hb =>
    hb.mono (j.common_le_fee _ hε.le ..)
  pays _ hε := d.echo.local_same A h hε

lemma legal_seed (a : Bool) {g : Pairing.Program X} (h : Pairing.Usable w X g) :
    d.Legal ((fixedSeedProgram g).recipe p a) :=
  d.legal_common a (common_seed f h)

lemma allowed_common {g : PairedOperator f X} (A : FixedLaurentProgram X) (h : A.HasUniformCost j f)
    (ha : (HeightScale.arch f).Models (fun i b =>
      Laurent.run (Sampling.arch j f i b) (s.z i b) (A (f.n i) b)) g.panelArch)
    (a : Bool)
    (hl : (HeightScale.loc j f).Models (fun i b =>
      Laurent.run (d.lamp.π i b) (d.point a i b) (A (f.n i) b)) g.panelLoc) :
    d.Allowed a g :=
  ⟨_, d.legal_common a h, ha, hl⟩

end PairedEvaluations
end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
