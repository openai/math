module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Console
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.MeasureTheory.Measure.Real
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
Length measure of the console.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Console
variable {C D : Ac.{0}} {J : AF C D} (W : Console J)

instance : MeasurableSpace W.S :=
  MeasurableSpace.generateFrom {s | IsClopen s}

theorem measurableSet (U : Clopens W.S) : MeasurableSet (U : Set W.S) :=
  MeasurableSpace.measurableSet_generateFrom U.isClopen


private theorem exists_measure (f : Clopens W.S → ℝ≥0∞) (hf : f ⊥ = 0)
    (ha : ∀ U V, Disjoint U V → f (U ⊔ V) = f U + f V) :
    ∃ μ : Measure W.S, ∀ U : Clopens W.S, μ U = f U := by
  classical
  have hr : IsSetRing {s : Set W.S | IsClopen s} :=
    ⟨isClopen_empty, fun _ _ => IsClopen.union, fun _ _ h k =>
      IsClopen.inter h (IsClopen.compl k)⟩
  let m := hr.addContent_of_union (fun s => if h : IsClopen s then f ⟨s,h⟩ else 0)
    (by rw [dite_eq_left isClopen_empty]; exact hf)
    (by
      intro s t hs ht h
      change IsClopen _ at hs ht
      rw [dite_eq_left (hs.union ht), dite_eq_left hs, dite_eq_left ht]
      exact ha ⟨s,hs⟩ ⟨t,ht⟩ (disjoint_iff.mpr (SetLike.coe_injective h.eq_bot)))
  have hσ : m.IsSigmaSubadditive := by
    intro u hu h
    change IsClopen _ at h
    obtain ⟨T, hT⟩ := h.isClosed.isCompact.elim_finite_subcover u
      (fun i => IsClopen.isOpen (hu i)) (Set.Subset.refl _)
    rw [hT.antisymm (Set.iUnion₂_subset fun _ _ => Set.subset_iUnion _ _)]
    exact (addContent_biUnion_le hr (fun i _ => hu i)).trans (ENNReal.sum_le_tsum _)
  refine ⟨_, fun U => (m.measure_eq hr.isSetSemiring rfl hσ U.isClopen).trans ?_⟩
  exact dite_eq_left U.isClopen

variable [Abel D] [Measured D] (X : C)

private theorem rank_add (U V : Clopens W.S) (h : Disjoint U V) :
    (len D).rk ((W.op (U ⊔ V)).app X) =
      (len D).rk ((W.op U).app X) + (len D).rk ((W.op V).app X) := by
  let r Z := ((W.op Z).app X).range
  have hi Z : ((W.op Z).app X).Idem := congrArg (fun a : AT J J => a.app X) (W.idem Z)
  have inf Z T : r (Z ⊓ T) = r Z ⊓ r T := by
    unfold r
    rw [W.op_inf, AT.seq_app]
    apply (hi Z).range_seq (hi T)
    rw [← AT.seq_app, ← W.op_inf, inf_comm, W.op_inf, AT.seq_app]
  have hm : Monotone r := fun Z T h => inf_eq_left.mp (by rw [← inf, inf_eq_left.mpr h])
  have sup : r (U ⊔ V) = r U ⊔ r V := by
    refine le_antisymm ?_ (sup_le (hm le_sup_left) (hm le_sup_right))
    unfold r
    rw [W.op_sup U V h, AT.add_app]
    rintro _ ⟨x,rfl⟩
    exact Sb.mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, ⟨x,rfl⟩, (Mor.add_apply ..).symm⟩
  change (len D).sb (r _) = (len D).sb (r _) + (len D).sb (r _)
  rw [sup, ← Length.modular, ← inf, h.eq_bot]
  simp [r, W.op_bot]

theorem probability (h : 0 < len D (J X)) :
    ∃ μ : Measure W.S, IsProbabilityMeasure μ ∧
      ∀ U : Clopens W.S, (len D).rk ((W.op U).app X) = len D (J X) * μ.real U := by
  have hn U := div_nonneg ((len D).rk_nonneg ((W.op U).app X)) h.le
  obtain ⟨μ, hμ⟩ := W.exists_measure
    (fun U => ENNReal.ofReal ((len D).rk ((W.op U).app X) / len D (J X)))
    (by simp [W.op_bot])
    (fun U V hd => by rw [W.rank_add X U V hd, add_div, ENNReal.ofReal_add (hn U) (hn V)])
  refine ⟨μ, ⟨(hμ ⊤).trans (by simp [W.op_top, h.ne'])⟩, fun U => ?_⟩
  rw [measureReal_def, hμ, ENNReal.toReal_ofReal (hn U), mul_div_cancel₀ _ h.ne']

end Console
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
