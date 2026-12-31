module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Composition of forward transports
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I}
variable (x : Years K S) (U : UFrame I) (a b : x.Layouts)
  (p : x.Buttons) (s : ℕ → ℕ) (c : Seal.Mode) (F : Face) (m : S.Records)

variable {x U a b p s F m} [DayLaw] [SealLaw]

private theorem enlarge_pointed
    (ha : (x.resize a).Grown U p s F m)
    (hb : (x.resize b).Grown U p s F m)
    (i : x.resizeIncludes U a b F m)
    {r f} (u :
      ((x.resize a).scene U F m).Points c ((x.resize b).venue U c F m) (.id _)
        ((((x.resize b).scene U F m).gen c).pre (i.seeds F.plainHead.eff)) r f) :
    x.enlarge U a b c F m = f := by
  obtain ⟨_,A⟩ := ha
  obtain ⟨_,B⟩ := hb
  unfold enlarge enlargeRep
  rw [dite_eq_left i]
  exact (A.lights c).ready.enter_eq ((B.lights c).ready.seated c)
    (A.lights c).staffed.bench (B.lights c).staffed.bench
    (Lab.Chart.admits _ (Lab.Route.enters_id _)) u

theorem enlarge_self (h : (x.resize a).Grown U p s F m) :
    x.enlarge U a a c F m = 𝟙 _ := by
  refine enlarge_pointed c h h (Hedge.Includes.refl _) (r := 1) ?_
  rw [Hedge.Includes.literallyRefl]
  exact Scene.Points.refl _ _

variable [EnlargeLaw]

/-- Composition. Doesn't require the outer layouts to have many common test roles. -/
theorem Enlarges.comp {d : x.Layouts} (h : x.Enlarges U a b p s F m)
    (k : x.Enlarges U b d p s F m) (c : Seal.Mode) :
    x.enlarge U a b c F m ≫ x.enlarge U b d c F m = x.enlarge U a d c F m := by
  have i := h.toGrowth.includes F m
  have j := k.toGrowth.includes F m
  have l : x.resizeIncludes U a d F m := i.trans j
  refine (enlarge_pointed c h.src k.tgt l
    (((h.points c).post (k.points c).toPassport).of_iso ?_)).symm
  rw [← i.literallyTrans _ j l]
  exact Graph.Rep.isoPre (k.points c).gen.some (i.seeds F.plainHead.eff)

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
