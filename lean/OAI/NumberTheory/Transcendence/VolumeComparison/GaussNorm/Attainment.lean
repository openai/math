module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.Mark
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.FinitePlaces

/-!
# Joint measurability and attainment for row-price observations

(p)-adic places. At every argument (even when we use the totalized `tsum`
at points of divergence). Winding = 1 for a generic phase in that coordinate;
also allow 0 = no generic phase, or winding positively (larger mesh).

For countable sequences; assumes the finite-polynomial maximum principle
for the designated family of unit tuples. Also records applicability to
the common pool.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds Tensor Puiseux PriceSelection
open Filter Topology MeasureTheory

variable {p : ℕ} [Fact p.Prime]
  {I J : Type} [Fintype J] {u : Ultrafilter I} {seq : I → J → ℂ_[p]}

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped OAI.Analysis.Harmonic PeriodBounds.ExactCosts

variable {M : PortLayout} {Y : Finset ℝ} {Q C K : Type} [Field K]
  (T : Test M Y Q C J K) {t : ℝ}
  [Fintype Q] [Fintype C] [Nonempty C]

/-- Evaluations on the torus (using flag y). -/
def panel (y : Y) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p]) (z : J → ℂ_[p])
    (a : (Q × M.port) × (bands M Y C).port) : ℂ_[p] :=
  w (a.2.1 y) * eval σ z (vec (stitch M Y T.block) a)

variable [PadicSchanuel.LocalWeights.HasFullValueGroup]

/-- Common argument of all the observed row quantities. -/
def scaled (wind : J → ℕ) (x : J → ℂ_[p]) (D : LocalUltralimit p u) (phase : J → SpreadDescent) (j : J) :
    SpreadDescent :=
  glaze D.lift (x j) * phase j ^ wind j

structure Seen (seq : I → J → ℂ_[p]) (D : LocalUltralimit p u) (phase : J → SpreadDescent)
    (wind : J → ℕ) : Prop where
  attained [Nonempty Q]
    (y : Y) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p]) (x : J → ℂ_[p]) :
    let g z := panel T y σ w (fun j => x j * z j ^ wind j)
    let r := vec (T.run (.frozen .full D.lift σ (scaled wind x D phase)) (D.ι ∘ w))
    (∀ a, D.R (r a) (fun i => g (seq i) a)) ∧
    ∀ (L : Layout Plane _) {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t),
      Hit u {z | ∀ j, ‖z j‖ = 1} seq (fun z => P.ρ L (g z)) ((D.lift.up P).ρ L r)
  joint [Countable I]
    {Ω : Type 1} [MeasurableSpace Ω] {t : ℝ}
    (σ : Ω → (K →+* ℂ_[p])) (P : Ω → OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t)
    (w : Ω → C → ℂ_[p]) (x : Ω → J → ℂ_[p]) :
    letI := borel ℂ_[p]
    (∀ k, Measurable (fun s => σ s k)) → Measurable P → Measurable w → Measurable x →
      let arg s := Port.frozen .full D.lift (σ s) (scaled wind (x s) D phase)
      (∀ h, Measurable fun s => T.fee (arg s) (D.ι ∘ w s) (D.lift.up (P s)) h) ∧
      ((∀ s c, w s c ≠ 0) → Measurable fun s => T.vol (arg s) (D.ι ∘ w s) (D.lift.up (P s)))

def Watch : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] {J : Type} [Fintype J] (g : Fountain p)
    (slot : J → ℕ), Function.Injective slot →
      Ringlet (fun b j => g.seq (slot j) (g.slot (slot j) b)) g.deluge
        ((WithAbs.equiv _).symm ∘ g.phase ∘ slot)) ∧
  ∀ {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup]
    {I J : Type} [Fintype J] {u : Ultrafilter I} {seq : I → J → ℂ_[p]}
    {D : LocalUltralimit p u} {phase : J → SpreadDescent}, Ringlet seq D phase →
    ∀ {M : PortLayout} {Y : Finset ℝ} {Q C K : Type} [Field K]
      [Fintype Q] [Fintype C] [Nonempty C] (T : Test M Y Q C J K)
      (wind : J → ℕ), Seen T seq D phase wind

end OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm
