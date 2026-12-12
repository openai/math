module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The fixed modular curve Γ(3)∖ℍ

For e.g. F.18 of *Arithmetic estimates*.

* `Ballast`: for any level ≥3, properties of a modular projection.
* `LevelThreeModel`: a presentation of the open curve (level 3).
* `LevelThreeCuspData`: explicit cusp geometry on a `Roof`.
* `Triad`: existence, core facts. Any Roof (finite normal cover)
  of the LevelThreeModel has LevelThreeCuspData. Roofs inside congruence level N have each
  width divisible by N; sufficiently deep such Roofs exist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Filter CongruenceSubgroup Function.Periodic
open scoped UpperHalfPlane MatrixGroups Real

class Ballast : Prop where
  model
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : ℍ → S} {N : ℕ} :
    3 ≤ N → Hol p → Function.Surjective p →
    (∀ z w, p z = p w ↔ ∃ γ : Γ(N), γ.val • z = w) →
    Model .hyp p ∧ (∃ d : deck p ≃* Γ(N), ∀ (γ : deck p) z, γ.val z = (d γ).val • z)

structure LevelThreeModel where
  Y : Type
  [top : TopologicalSpace Y]
  [charts : ChartedSpace ℂ Y]
  [surf : IsSurface Y]
  [conn : ConnectedSpace Y]
  [meas : MeasurableSpace Y]
  [borel : BorelSpace Y]
  p : ℍ → Y
  fleet : Fleet .hyp p
  gamma : Γ(3) ≃* deck p
  gamma_apply : ∀ γ τ, (gamma γ).val τ = γ.val • τ
  g : ConformalMetric Y
  fits : Fits .hyp p g

attribute [instance] LevelThreeModel.top LevelThreeModel.charts LevelThreeModel.surf LevelThreeModel.conn LevelThreeModel.meas LevelThreeModel.borel

def inCore (H : ℝ) (τ : ℍ) : Prop := ∀ γ : SL(2, ℤ), (γ • τ).im ≤ H

def LevelThreeModel.kernel (R : LevelThreeModel) (r : Roof R.p) : Subgroup Γ(3) := r.ψ.ker.comap R.gamma

def LevelThreeModel.Deep (R : LevelThreeModel) (r : Roof R.p) (N : ℕ) : Prop :=
  ∀ γ ∈ R.kernel r, γ.val ∈ Γ(N)

def cuspRadius (w : ℕ) (H : ℝ) : ℝ := Real.exp (-2 * π * H / w)

structure LevelThreeCuspData (R : LevelThreeModel) (r : Roof R.p) where
  I : Type
  [fin : Fintype I]
  β : I → SL(2, ℤ)
  w : I → ℕ
  pos : ∀ i, 0 < w i
  c : I → Tile r.cap.X
  source : ∀ i, (c i).source = Metric.ball 0 (cuspRadius (w i) 1)
  param : ∀ i (τ : ℍ), 1 < τ.im → c i (qParam (w i) τ) = r.cap.ι (r.q (β i • τ))
  centers : range (fun i => c i 0) = (range r.cap.ι)ᶜ
  disjoint : Pairwise fun i j => Disjoint (c i).target (c j).target
  dvd : ∀ {N}, R.Deep r N → ∀ i, N ∣ w i
  complete : ∀ (τ : ℍ), ¬ inCore 1 τ → ∃ i, r.cap.ι (r.q τ) ∈ (c i).target
  bound : ∑ i, w i ≤ (Gamma 3).index * Nat.card (deck r.b)
  /-- Representatives for modular cusps: kernel ∖ SL₂(ℤ) / (± translations). -/
  reps : ∀ γ : SL(2, ℤ), ∃! i, ∃ δ ∈ R.kernel r, ∃ n : ℤ,
    let b := δ.val * β i * ModularGroup.T ^ n
    γ = b ∨ γ = -b
  width : ∀ i n, ((w i : ℤ) ∣ n) ↔
    ∃ δ ∈ R.kernel r, δ.val = β i * ModularGroup.T ^ n * (β i)⁻¹
  tails (H : ℝ) (τ : ℍ) : ¬ inCore H τ ↔ ∃ (i : I) (z : ℍ), H < z.im ∧ r.q τ = r.q (β i • z)
  widths : 2 * (∑ i, w i) = (Gamma 3).index * Nat.card (deck r.b)

attribute [instance] LevelThreeCuspData.fin

class Triad : Prop where
  reef : Nonempty LevelThreeModel
  core_mono {H H' : ℝ} {τ : ℍ} : H ≤ H' → inCore H τ → inCore H' τ
  core_smul (H : ℝ) (γ : SL(2, ℤ)) (τ : ℍ) : inCore H (γ • τ) ↔ inCore H τ
  core_high {τ : ℍ} : 1 ≤ τ.im → ∀ H, inCore H τ ↔ τ.im ≤ H
  core_exhaust {K : Set ℍ} : IsCompact K → ∀ᶠ H in atTop, ∀ τ ∈ K, inCore H τ
  core_reduce (H : ℝ) : ∃ K : Set ℍ, IsCompact K ∧
    ∀ τ, inCore H τ → ∃ γ : Γ(3), γ.val • τ ∈ K
  deep (R : LevelThreeModel) (A : Subgroup Γ(3)) [A.FiniteIndex] (N : ℕ) :
    0 < N → ∃ r : Roof R.p, R.kernel r ≤ A ∧ R.Deep r N
  kernel_iff (R : LevelThreeModel) (r : Roof R.p) (τ τ' : ℍ) :
    r.q τ = r.q τ' ↔ ∃ γ ∈ R.kernel r, γ.val • τ = τ'
  core_q (R : LevelThreeModel) (r : Roof R.p) {τ τ' : ℍ} :
    r.q τ = r.q τ' → ∀ H, inCore H τ ↔ inCore H τ'
  spires (R : LevelThreeModel) (r : Roof R.p) : Nonempty (LevelThreeCuspData R r)
  core_lift (R : LevelThreeModel) (r : Roof R.p) (H : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ τ, inCore H τ → ∃ z ∈ K, r.q z = r.q τ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
