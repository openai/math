module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-!
# Arithmetic phase data of a request
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

namespace Request

variable {K F : GField} (r : Request K F) (v : r.V)

lemma phase_span : r.world.span ≤ (r.place v).phaseData.L :=
  le_trans (show (1:ℝ)/10 ≤ 1/2 by norm_num) (r.place v).phaseData_valid.L_bound

lemma phase_L : (r.place v).phaseData.L = r.world.L v := by
  rw [FinPlace.phaseData_L, place, FinPlace.p_restrict]
  rfl

lemma phase_step (k) :
    (r.place v).phaseData.row ((r.world.frob v)⁻¹ k) =
      (r.place v).phaseData.step ((r.place v).phaseData.row k) :=
  ((r.place v).step_row k).symm

lemma phase_e (ord : v ∈ r.world.ordinary) : (r.place v).phaseData.e = 1 := by
  apply ord (r.place v)
  rw [FinPlace.restrict_rat, place, FinPlace.p_restrict]

lemma phase_inj (ord : v ∈ r.world.ordinary) :
    Function.Injective (r.place v).phaseData.row := by
  intro g h eq
  have card := (r.place v).phaseData_valid.card_fiber ((r.place v).phaseData.row h)
  have sub := (Nat.card_eq_one_iff_unique.mp (card.trans (r.phase_e v ord))).1
  exact congrArg Subtype.val (sub.elim ⟨g, eq⟩ ⟨h, rfl⟩)

end Request
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
