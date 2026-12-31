module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.CapLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.BPencil

/-!
# Boosting roots

Into a roots roster tensor on an indicated sector-dependent family of
passive factors, with leases signed. This interface asks for a joint
placard on the boosted roster, with a B sector law (only integer
probes needed), and the following **capacity** property: limsup
extra through any A-regular cut of pulses on a B axis is bounded
above by some value β (depending on axis). If all these values are
above −∞, the cut is joint regular with B degrees at least these β.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

open scoped Ac
open AlignCal Entangle Var

variable {M : ModeAlg} {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
  [Abel C] [Measured C] [LengthComplete C]

section

variable {S : Stage M N C} {σ J : Type} [Fintype σ] [Fintype J] [DecidableEq J]
  {w : Ctx Noise} [DecidableEq w.pos]
  {X : σ → C} {B : σ → N} {Y : σ → C}

structure Boosted (κ : Fin 2 → ℝ) (Pro : Provenance C)
    (r : Roots S w X) (q : w.pos → ℝ)
    (e : ∀ s, IsoA (Y s) (S.amp (B s)))
    (a : ∀ s, Lease τ (J ⊕ J → ℤ) (B s))
    (D : Placard (fun s => X s ⊗ₒ Y s) (Ports w J)) : Prop where
  plate : Pencil.Plate κ Pro (r.boost id B e) q D
  price (s) (v : Ports w J → ℤ) :
    D.slope s (probe 1 (fun i => v i)) = (a s).q (v ∘ Sum.inr)
  covers {U} : (r.boost id B e).Regular U →
    ∃ β : J ⊕ J → EReal,
      (∀ j, CapLimit S.amp.toAF X e a U (Pi.single j 1) (β j)) ∧
      ((∀ j, ⊥ < β j) →
        D.chart.reg U ∧ ∀ j, β j ≤ ↑(D.chart.d (probe 1 (Pi.single (.inr j) 1)) U))

end

def Boosts (S : Stage M N C) (κ : Fin 2 → ℝ) (Pro : Provenance C)
    (p : Signs τ N) : Prop :=
  ∀ {J σ : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype σ]
    {w : Ctx Noise} [Nonempty w.pos] [DecidableEq w.pos]
    {X : σ → C} (r : Roots S w X) (q : w.pos → ℝ)
    (B : σ → N) {Y : σ → C} (e : ∀ s, IsoA (Y s) (S.amp (B s)))
    (a : ∀ s, Lease τ (J ⊕ J → ℤ) (B s)),
    r.Valid → (∀ s, p (a s)) → ∃ D, Boosted κ Pro r q e a D

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press
