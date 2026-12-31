module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-! # Leasing a studio station -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG Lab

variable {ι : Type}

/-- Licence companion presenting the venue via a particular studio. -/
def Lease (U : Studio ι) (L : Lab ι) (b : ℕ) (m : Seal.Mode)
    (V : Venue L) (g : U.seed.Rep V.C.Obj) : Prop :=
  U.Valid L b ∧ ∃ e : ((U.stage L).sec m).C ≅ V.C, (U.stage L).At m V.P.price g 1 e.hom

variable {U : Studio ι} {L : Lab ι} {b : ℕ} {m : Seal.Mode}
    {V : Venue L} {g : U.seed.Rep V.C.Obj}

theorem Lease.forward (p : Lease U L b m V g) :
    ∃ e : V.C ≅ ((U.stage L).sec m).C,
      (∀ ⦃z⦄, z ∈ L.tube →
        e.hom.Shows (V.P.price z) (((U.stage L).sec m).P.price z) 1) ∧
      Nonempty (g.post e.hom.h ≅ (U.stage L).gen m) := by
  obtain ⟨-,e,f⟩ := p
  refine ⟨(asIso e.hom).symm, fun z hz => ?_, ⟨?_⟩⟩
  · refine DMap.shows_of_trans (f.shows hz) ?_
    change (inv e.hom ≫ e.hom).Shows _ _ _
    rw [IsIso.inv_hom_id,one_mul]
    exact .refl _
  · exact Graph.Rep.isoPost f.gen.some.symm _ ≪≫
      ((U.stage L).gen m).postIso (DMap.hUnit e.hom).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
