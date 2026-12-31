module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-! Abstract orbit and evaluation part of the charge argument. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Module

variable {k : Type} [Field k] {G D : Type*} [Group G]
  {X : FRep k G}

/-- Suppose every evaluation (at x in D) of some abstract orbit
is given by a matrix coefficient of the same simple model orbit.
Then there is a faithful intertwining of orbits, and the evaluations
span all such matrix coefficients. -/
theorem charge_orbit (hx : X.Simple) (w : X)
    (hw : Submodule.span k (Set.range fun g ↦ X.ρ g w) = ⊤)
    (t : G → End k (D → k)) (y : D → k) (hne : y ≠ 0)
    (h1 : t 1 y = y) (ht : ∀ g h, t g (t h y) = t (g * h) y)
    (coef : Dual k X →ₗ[k] (G → k)) (hc : ∀ ℓ g, coef ℓ g = ℓ (X.ρ g w))
    (hm : ∀ x, (fun g ↦ t g y x) ∈ LinearMap.range coef) :
    ∃ L : X →ₗ[k] (D → k), Function.Injective L ∧
      L w = y ∧ (∀ g v, L (X.ρ g v) = t g (L v)) ∧
      Submodule.span k (Set.range fun x g ↦ t g y x) = LinearMap.range coef := by
  choose ℓ hℓ using hm
  let L := LinearMap.pi ℓ
  have Lw g : L (X.ρ g w) = t g y :=
    funext fun x ↦ (hc (ℓ x) g).symm.trans (congr_fun (hℓ x) g)
  have L1 : L w = y := by simpa [h1] using Lw 1
  have comm g v : L (X.ρ g v) = t g (L v) := by
    refine DFunLike.congr_fun (show L.comp (X.ρ g) = (t g).comp L from ?_) v
    apply LinearMap.ext_on hw
    rintro _ ⟨h,rfl⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply, ← End.mul_apply, ← map_mul,Lw,Lw,ht]
  let ker : X.Subrep := {
    toSubmodule := LinearMap.ker L
    apply_mem_toSubmodule := by
      intro g v hv
      rw [LinearMap.mem_ker,comm,LinearMap.mem_ker.mp hv,map_zero]
  }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rcases hx.eq_bot_or_top ker with e|e
    · exact congrArg Subrepresentation.toSubmodule e
    · have : w ∈ ker := by rw [e]; trivial
      exact (hne (L1.symm.trans this)).elim
  refine ⟨L,hi,L1,comm,?_⟩
  let p := Submodule.span k (Set.range ℓ)
  have bot : p.dualCoannihilator = ⊥ := by
    rw [← le_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    apply hi
    rw [map_zero]
    rw [Submodule.mem_dualCoannihilator] at hv
    exact funext fun x ↦ hv (ℓ x) (Submodule.subset_span ⟨x,rfl⟩)
  have top : p = ⊤ := by rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := p),
    bot,Submodule.dualAnnihilator_bot]
  rw [← funext hℓ]
  change Submodule.span k (Set.range (coef ∘ ℓ)) = _
  unfold p at top
  rw [Set.range_comp, ← Submodule.map_span, top, Submodule.map_top]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
