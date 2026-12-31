module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeLaw.Principalize
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.GaleProof

/-!
# Climb via gale
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}


namespace Crewed
variable [PrincipalizeLaw S] [AirAPI S] [ClimateAPI S]
  [LiftAPI R.toGround] [ChartedAPI R.k] [LandAPI S]

lemma proveClimbLaw : ClimbLaw S where
  principalize {A} X he I fg h ht := by
    have w : Weed X.farm.job I := by
      refine ⟨fg,?_⟩
      intro p
      induction p using Pt.inductionField with
      | point K x =>
        rw [I.mem_good]
        exact fun nz le => nz ((QC.Sec.zeroSet_field ..).mpr (le (ht x)))
    obtain ⟨Y,a,n,-,s,p⟩ := PrincipalizeLaw.ideal X.nice.layer X.nice.noble.toClean w h
    have e : X.M.jobLift.trans a.lift = Y.jobLift := by
      exact congrArg (Job.Lift.mk _) a.over
    have y := X.nice.noble.trans X.nice.layer.clean n
    rw [e] at y
    have loose : Y.Loose A.N := by rw [he]; exact Y.loose_exact
    let Z : A.Rig := ⟨_,X.r,Y,nice_of_noble y X.nice.layer,loose,X.high⟩
    exact ⟨Z,⟨a.modelMap,rfl,.refl _,a.equiv⟩,s,p.ideal⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
