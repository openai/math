module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedRotation

/-!
# Rotating a bounded class backwards
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {s t : List (Step n E)} {a b : ℕ}

variable (p k σ) in
def bounded.turned (u v : List (Step n E))
    (_es : s = u++v) (_et : t = v.map (Step.map σ) ++ u)
    (h : v.length + a ≤ b) :
    bounded p k σ t a ⟶ bounded p k σ s b := by
  subst s; subst t
  exact bounded.unrotate p k σ u v h

namespace MarkCH
variable [Finite E] [ChowBM k] [Biv (Space k)] [Good (pt k)] [ProperCancel (Space k)]
    [MarkProper p k n E] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

lemma rotation_symm_inject (u v : List (Step n E))
    (es : s = u++v) (et : t = v.map (Step.map σ) ++ u)
    (h : v.length + a ≤ b) (x : Op (bounded p k σ t a).toPt) (m : W) :
    (rotation ρ u v es et).symm (inject ρ x m) =
      inject ρ (x.post (bounded.turned p k σ u v es et h) rfl) m := by
  rw [LinearEquiv.symm_apply_eq]
  subst s; subst t
  exact (rotate_inject_unrotate ρ h x m).symm

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
