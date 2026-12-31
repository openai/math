module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PatchLaws
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.RequestPhase
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWild
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchOrd

/-!
# Origin collision laws for requests from wedge laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

private lemma stocked {K F : GField} (r : Request K F) (v : r.V) :
    Skin.Stocked (r.place v).phaseData := by
  intro g h ne eq t
  obtain ⟨k, rfl⟩ := (r.place v).phaseData_valid.row_surj t
  let d := g⁻¹ * k
  have e : g * d = k := mul_inv_cancel_left _ _
  refine ⟨g * d, h * d, by rw [e], ?_, fun _ he => ne (mul_right_cancel he), ?_⟩
  · rw [pow_zero, ← e]
    exact ((r.place v).row_mul_right h g d).mpr eq.symm
  · rw [PhaseData.cross, ite_eq_left rfl, FinPlace.phaseData_contact, FinPlace.phaseData_contact,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem patchThm : PatchThm := by
  intro K F r v R _ _ S B g
  have h := (r.place v).phaseData_valid
  have a := r.phase_span v
  have stock := stocked r v
  have o (ord : v ∈ r.world.ordinary) : Skin.Ordinary (r.place v).phaseData r.world v :=
    ⟨(r.phase_L v).symm, a, r.phase_e v ord, r.phase_inj v ord, r.phase_step v⟩
  constructor
  · intro _ _ hw hu _ _ hx hy _ s le fit _ hT depth
    exact g.coincide h a hw hu hx hy s le fit hT depth
  · intro _ hw _ _ _ hx fit _ s _ hT
    exact g.defect h a stock hw hx fit s hT
  · intro _ hw _ hx fit _ room
    exact g.sits_inside h a hw hx fit room
  · intro _ _ hw _ _ _ hx hy s e fit
    exact g.critical_shift h a hw hx hy s e fit
  · intro _ hw _ _ _ hx fit s _ room
    exact g.split_tame h a stock hw hx fit s room
  · intro _ hw _ hx fit _ room _ hs
    exact g.sandwich h a hw hx fit room hs
  · intro ord _ _ _ _ hw le fit _ hk hp _ hT depth
    exact g.forward h (o ord) hw le fit hk hp hT depth
  · intro ord _ _ _ _ _ hu' hu hw fit _ hk hp _ _ hs _ depth room
    exact g.reverse h (o ord) hu' hu hw fit hk hp hs depth room

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
