module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.MeanBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PointwiseComparison

/-!
# PacketReindexing including home participation

Internal lemma interface for *Arithmetic estimates* §§6–7.

Adapted from ArithmeticOrbits.PacketReindexing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter HodgeBounds ReturnBounds MarkedSystems SchwarzBounds

structure Roped : Prop where
  twig {J K : Type} [Finite J] {H : Hall} {s : Slip H}
    {M : Dart s.Z} {C : EtaleActionCover M} {c : Catch s.Z C.T} {tag : J → M.I}
    (w : Packets s C c tag) (j₀ : J) (a : K → J) :
    ∃ b : MarkedOrbitBranch H K, (∀ k, a k = j₀ → b.HomeAt k) ∧ (∃ j, b.leaf.δ = w.mass j) ∧
      (∀ {τ : Type} [Fintype τ] (g : τ → H.A),
        Arith.affineHeight (fun i => b.pt (g i)) = c.ht (s.pass.ψ ∘ g)) ∧
      ∀ k (p : Pick b.leaf k), ∃ (u : w.P (a k)) (t : s.Z.Anchor),
        b.plays p = s.mark (w.z (a k) u) ∧
        M.act t (tag j₀) = tag (a k) ∧
        b.jump p = H.moor (s.pass.lift s.Z.zero) (s.pass.lift s.Z.zero)
          (s.pass.sendLift s.Z.zero s.Z.zero t)

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
