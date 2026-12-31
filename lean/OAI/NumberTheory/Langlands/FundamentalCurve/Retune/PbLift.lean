module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Symbol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Principal

/-! Transport of height lifts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

variable (e : Retag k l) {R S : CommAlgCat.{0} k}

lemma verticalPrincipal (i : R ≅ S) (x) :
    x ∈ Trop.principals k R ↔ Retag.tropIso i x ∈ Trop.principals k S := by
  refine ⟨Trop.map_mem_principals i.hom.hom, fun h => ?_⟩
  rw [← (Retag.tropIso i).symm_apply_apply x]
  exact Trop.map_mem_principals i.inv.hom h

lemma principal (x) :
    x ∈ Trop.principals k R ↔ e.tropic R x ∈ Trop.principals l (e.al R) := by
  rw [Trop.mem_principals,Trop.mem_principals]
  refine exists_congr fun n => and_congr .rfl (exists_congr fun u => ?_)
  rw [← (e.tropic R).injective.eq_iff, map_nsmul, e.tropic_prin]

variable (d : Deco (e.al R))

def pbTropic := e.tropicAt (e.pbIso d)

lemma pbPrincipal (x) :
    x ∈ Trop.principals k _ ↔ pbTropic e d x ∈ Trop.principals l _ :=
  (principal ..).trans (verticalPrincipal _ _)

lemma merTropic_pb (x) :
    e.merTropic d (Trop.map ((e.deco d).inc ≫ (e.deco d).mer).hom x) =
      Trop.map (d.inc ≫ d.mer).hom (pbTropic e d x) := by
  unfold Retag.merTropic pbTropic
  refine e.tropicAt_map ?_ x
  rw [e.via_comp, Category.assoc, e.merIso_under, ← Category.assoc, e.pbIso_over]

namespace Tune
variable {e} [Points k] [Points l] {neg : Bool} (t : Tune e neg)

lemma verticalLift (i : R ≅ S) (p x) :
    Phi.Lift p x ↔ Phi.Lift (phiIso i p) (Retag.tropIso i x) := by
  refine ⟨fun h => h.map i.hom, fun h => ?_⟩
  rw [← (phiIso i).symm_apply_apply p, ← (Retag.tropIso i).symm_apply_apply x]
  exact h.map i.inv

lemma lift (p x) :
    Phi.Lift p x ↔ Phi.Lift (t.pi R p) (e.tropic R x) := by
  unfold Phi.Lift BillAtom.Term
  refine exists_congr fun n => and_congr .rfl ?_
  rw [← map_nsmul]
  refine exists_congr fun u => ex_proof (t.theta _) fun h _ => ?_
  unfold BillAtom.Coord.term
  rw [← (e.tropic R).injective.eq_iff, map_smul, e.tropic_of_tuple]

lemma pbLift (p x) :
    Phi.Lift p x ↔ Phi.Lift (t.pb d p) (pbTropic e d x) :=
  (t.lift ..).trans (verticalLift _ _ _)

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
