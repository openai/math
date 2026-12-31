module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble.Setlist

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT.Ensemble
open Lab AG Space _root_.Filter Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {d : Dial S σ}
  {i : R.I} {j a : ℕ} {ι : Type}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]

open ChartBook Lamp
variable [PlateauAPI R]
  {ρ : Type} [Finite ρ] {E : B.Edition ρ}
  {d' : Dial T τ}
  {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
  {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
  {I : Interval}
  {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}

/-- `Accord.balance` for combined prices of decorated tuples, with M carrying
injected terms. Use with act_inject or rotation_symm_inject. -/
theorem amount_balance (armed : B.Armed)
    (D : Finset ι) {b : ℕ}
    {e : ι → (S.profile i).Aux → ℕ} {e' : ι → (T.profile i).Aux → ℕ}
    (h : ∀ k, Accord A B d' i g p I j (e k) (e' k) M)
    (x : ι → Input S i a) (x' : ι → Input T i b) (w : B.D.plaques.simple)
    (move : ∀ k, M (MarkCH.inject B.D.stepRep (x k) w) =
      MarkCH.inject B.D.stepRep (x' k) w) :
    ∀ᶠ Y : B.Rig in atTop, ∀ y : E.chart.shelf.Active Y,
      Balance y I j (rx f.width 1) (rx g 1)
        (amountSent p j e x D w)
        (amountSent (Freight.widen (B.alcove d') E.chart g) j e' x' D w) := by
  have per (k : ↥D) := (h k).balance armed (MarkCH.inject B.D.stepRep (x k) w)
  filter_upwards [eventually_all.mpr per] with Y p y
  refine balance_sum D _ _ (fun i hi => ?_)
  have z := p ⟨i,hi⟩ y
  rwa [move] at z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
