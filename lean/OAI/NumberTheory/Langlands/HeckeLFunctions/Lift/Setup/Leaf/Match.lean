module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.DetectorAPI
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Trial
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse

/-!
# Matching global lifts to weight equality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {wT : PSquare ℝ V →L[ℝ] W} {wP : P →ₗ[ℝ] W}

/-- Profile and tensor weights match the global-lift domain exactly,
including a column detector. -/
structure Match (l : U.Leaf V)
    (wT : PSquare ℝ V →L[ℝ] W) (wP : P →ₗ[ℝ] W) : Prop where
  global (t p) : (∃ d, U.ext.Global (l.label (t,p)) d) ↔ wT t = wP p
  domain (t p) : (t,p) ∈ l.domain ↔ wT t = wP p
  detected : U.Detected (l.forms.restrictScalars ℝ) wT wP

/-- Achievement at equal weights forces the precise characterization. -/
lemma Ready.match_weights (r : l.Ready X) (red : U.ext.Chart U.star X)
    (det : U.Detective X (l.forms.restrictScalars ℝ) wT)
    (tune : Tunable wT wP)
    (attain : ∀ t p, wT t = wP p → (t,p) ∈ l.domain) :
    l.Match wT wP := by
  have h := det.detect wP {
    fill := fun p => let ⟨_,h⟩ := r.localLift 0 p; ⟨_,_,red.presented.mpr h⟩
    attain := fun t p e =>
      ⟨_,r.globalLift (attain t p e),r.presented (attain t p e)⟩
    tune := tune
  }
  let S := LinearMap.ker ((wT.toLinearMap.comp (.fst _ _ _)) -
    (wP.comp (.snd _ _ _)))
  have hs : (U.red.trial l.label).Detected D.J S :=
    let ⟨C,T,h⟩ := h
    ⟨C,T,fun i x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))⟩
  have he {t p d} (g : U.ext.Global (l.label (t,p)) d) : wT t = wP p :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (U.red.global_mem l.label hs
      (Extension.global_reduce_iff.mpr g)))
  exact ⟨fun t p => ⟨fun ⟨_,g⟩ => he g,fun e => ⟨_,r.globalLift (attain t p e)⟩⟩,
    fun t p => ⟨fun hx => he (r.globalLift hx),attain t p⟩,h⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
