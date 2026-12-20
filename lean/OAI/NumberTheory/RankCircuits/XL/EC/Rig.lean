module

public import OAI.NumberTheory.RankCircuits.XL.EC.Cardinal
public import OAI.NumberTheory.RankCircuits.XL.EC.Spinnaker

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Reef
open Nat (Primes)
open scoped Matrix

variable [Ledge] {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Primes}

theorem hoist (r : GRes p) (b : Leaf p →+ Pt (spread E QB))
    (inj : Function.Injective b) (act : ∀ (g : GQ) x,
      Pt.act (g : QB →+* QB) (b x) = b (r.rho g *ᵥ x)) :
    ∃ V : GRep p, Realizes E V ∧ V.bar = r := by
  obtain ⟨V,t,e⟩ := Ledge.based b inj
  subst b
  refine ⟨V,⟨t⟩,Resid.ext fun g => ?_⟩
  have h (x) : V.bar.rho g *ᵥ x = r.rho g *ᵥ x :=
    inj ((t.residue_action g x).symm.trans (act g x))
  exact Matrix.ext_of_mulVec_single fun _ => h _

theorem rig (hp : 3 ≤ p.val) (nc : ¬Clear p E) :
    ∃ V : GRep p, Realizes E V ∧ Framed V.bar ∧ ¬V.Adequate := by
  obtain ⟨V,⟨t⟩⟩ := Ledge.tate E p
  obtain ⟨u,h⟩ := framedTilt hp V.bar
  suffices ∃ W : GRep p, Realizes E W ∧ W.bar = V.bar.tilt u by
    obtain ⟨W,w,e⟩ := this
    exact ⟨W,w,e.symm ▸ h,fun a => nc ⟨W,w,a⟩⟩
  refine hoist _ (t.residue.comp (Matrix.mulVecLin (u⁻¹).val).toAddMonoidHom) ?_ ?_
  · intro x y e
    have : (u⁻¹).val *ᵥ x = (u⁻¹).val *ᵥ y := t.residue_injective e
    simpa [Matrix.mulVec_mulVec] using congrArg (u.val *ᵥ ·) this
  · intro g x
    change Pt.act _ (t.residue ((u⁻¹).val *ᵥ x)) =
      t.residue ((u⁻¹).val *ᵥ turn u (V.bar.rho g) *ᵥ x)
    rw [t.residue_action, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      turn_def, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
