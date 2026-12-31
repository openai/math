module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i a}

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

/-- Chamber-ready. This qualification is available uniformly as a function
of shape only, for all ordnances with sufficiently high floor. -/
structure Roomy (A : Ordnance S) : Prop where
  body : A.Body
  armed : A.Armed

omit [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)] [ChowBM R.k] [Biv (Space R.k)]
  [ChowCharge R.k] [ReelBase R] [ReelLegend R] in
lemma Roomy.ready [Subsingleton R.I] (a : Roomy A) (p : A.D.Portrait) : A.WTReady :=
  ⟨inferInstance,a.body,p⟩

/-- Compact supported charge assertions. -/
structure Launch (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)] :
    Prop where
  roomy (S : Shape R) : ∃ l, ∀ A : Ordnance S, l ≤ A.floor → Roomy (S := S) A
  /-- Main statement. -/
  compact [Subsingleton R.I] {S : Shape R} {A : Ordnance S} (r : Roomy A)
      (p : A.D.Portrait) {σ : Type} [Finite σ] {d : Dial S σ}
      (hd : d.Valid) (i : R.I) (j : ℕ) (e) :
    Compact A d i j e

  /-- Further hypotheses for associated results including polarization coherence. -/
  sound : (charged R).Sound
  plateau : PlateauAPI R

end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
