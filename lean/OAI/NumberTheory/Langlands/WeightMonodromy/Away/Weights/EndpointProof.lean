module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Endpoint
public import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.SameRoots

/-!
# Purity endpoint from P7 weight and trace theorems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open FRep

theorem purityEndpoint : WeightTheorem → TraceIndependence → Purity := by
  intro weight tr F _ _ a E β test
  obtain ⟨self,D,_,_,fam⟩ := tr a E β test
  refine ⟨self,?_⟩
  intro b tb
  obtain ⟨r,_,_,joint⟩ := fam b tb
  have h := WeightTheorem.weighted b.ok (r.arithmeticBound b.ok.finitelyRamified)
  refine ⟨h, ?_, ?_⟩
  · intro w v hv n
    exact (h.roots w v hv).coeff_integral ((b.X.weightBlock w).charpoly_monic _)
      (IsAlgClosed.splits _) (h.integral w v hv) n
  intro c tc K _ _ f V W lab w
  have j := (joint c tc f).2
  apply goodWeight_iff_of_sameRoots (ι := b.ι) (ι' := c.ι)
  filter_upwards [(b.ok.galRes f).eventually_bigGood, (c.ok.galRes f).eventually_bigGood]
    with v bv cv
  exact (j.jordan lab.1 lab.2.1 lab.2.2 v bv cv).roots

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
