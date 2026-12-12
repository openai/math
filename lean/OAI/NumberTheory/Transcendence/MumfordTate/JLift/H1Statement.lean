module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtCycle


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.H1

open Arith.Local Deep Matrix

/-- A section-valued continuous cocycle which is de Rham
(i.e. a coboundary at each evaluation in BDPlus)
is a coboundary, plus a possible Kummer term at slope 1. -/
def Theorem : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (M : Model p)
    {h : ℕ} [NeZero h]
    {G : OpenSubgroup (GQp p)},
    (∀ (g : G) (a : M.E h), g.val • M.incl h a = M.incl h a) →
  ∀ {w : Type} [Fintype w] [DecidableEq w]
    (W : G →* Matrix w w (M.E h)),
    Continuous W →
    (∀ g : G, g.val ∈ inertia p → W g = 1) →
  ∀ (κ : GQp p → ℤ_[p]) (ℓ : BD p),
    Continuous κ →
    ℓ ∈ BD.fil p 1 →
    (∀ g, BD.act g ℓ = ℓ + algebraMap ℤ_[p] _ (κ g) * BD.t (eps p)) →
    ℓ ∉ (IntermediateField.adjoin ℚ_[p] (BC p : Set (BD p))) →
  ∀ {d : ℤ}, 0 < d →
  ∀ (z : G → w → M.C h),
    Continuous z →
    (∀ g j, M.Homogeneous d (z g j)) →
    (∀ g k, z (g*k) = z g + ((W g).map (M.incl h)) *ᵥ (g.val • z k)) →
    (∀ i, ∃ b : w → BDPlus p, ∀ g : G,
      (fun j => M.eval (z g j i)) =
        ((W g).map fun a => M.eval (M.incl h a i)) *ᵥ
          (fun j => BDPlus.act g.val (b j)) - b) →
    ∃ (x : w → M.C h) (v : w → M.E h),
      (∀ j, M.Homogeneous d (x j)) ∧
      (∀ g : G, W g *ᵥ v = v) ∧
      (d ≠ h → v = 0) ∧
      ∀ g : G, z g = ((W g).map (M.incl h)) *ᵥ (g.val • x) - x +
        (κ g.val : ℚ_[p]) • (fun j => M.tCycle h * M.incl h (v j))

end OAI.NumberTheory.Transcendence.FF.H1
