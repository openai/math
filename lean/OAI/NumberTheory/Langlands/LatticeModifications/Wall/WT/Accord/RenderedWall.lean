module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Rendering
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScaleBalance

/-!
# Asymptotic payment across wall

Rotation as well. Transmission of pricing across an accord.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG _root_.Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {I : Interval} {r : ℕ → ℕ} {L : ∀ {a}, Input S i a → Input T i (r a)}

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R]

open ChartBook

namespace Accord
variable {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}
    (h : Accord A B d' i g p I j e e' M)

variable (armed : B.Armed)

include h armed
variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas B.D)

/-- On meters killing loss, any rendering on the right yields that on
the left (needs no cap on the left). This includes the scalar-inverted
comparison on continuous weights. -/
theorem mirrored
    (MC : MarkCH C.rep (S.profile i).word →ₗ[ℂ] MarkCH C.rep (T.profile i).word)
    (step : ∀ {a} (x : Input S i a) u, M (MarkCH.inject B.D.stepRep x u) =
      MarkCH.inject B.D.stepRep (L x) u)
    (move : ∀ {a} (x : Input S i a) u, MC (MarkCH.inject C.rep x u) =
      MarkCH.inject C.rep (L x) u)
    {U : Filter E.chart.Spot}
    (hi : U ≤ E.chart.season)
    (flat : ∀ᶠ s in U, ∀ F ∈ I.loss _, F s.meter = 0)
    {J}
    (read : rendered C
      (WT.shipped (Freight.widen (B.alcove d') E.chart g) i j e') U J) :
    rendered C (WT.shipped p i j e) U (I.ratio • (J ∘ₗ MC)) := by
  constructor
  · intro a x
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,move]
    exact (continuous_const (y := I.ratio)).smul (read.1 (L x))
  intro z
  have square : MC ∘ₗ boardStep C = boardStep C ∘ₗ M := by
    refine MarkCH.inject_ext _ fun _ x y => ?_
    rw [LinearMap.comp_apply,boardStep_inject,LinearMap.comp_apply,step,boardStep_inject,move]
  have sq : MC (boardStep C z) = boardStep C (M z) := LinearMap.congr_fun square z
  rw [LinearMap.smul_apply,LinearMap.comp_apply,sq]
  refine ((read.2 (M z)).const_smul I.ratio).congr' ?_
  filter_upwards [((high (b := E.chart)).mono_left hi).eventually (h.balance armed z),flat]
    with s b k
  exact (sub_eq_zero.mp (k _ (b s.active).gap)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord
