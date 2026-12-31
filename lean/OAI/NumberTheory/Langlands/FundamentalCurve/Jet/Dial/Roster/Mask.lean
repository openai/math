module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Rig
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.KernelLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Crop

/-!
# Profile facets and Boolean masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}
variable (r B)

def facet (w) (f : ι → Profile G) : (r.S B w).Cut :=
  (r.mixer B w).gen.join fun i => (r.label i).slotK B _ (f i)

lemma mask_eq (w) {E : Set (TimeGroup G)} (hE : MeasurableSet E) :
    r.mask B w E = r.facet B w (fun _ => B.profile.restrict hE.compl) := by
  simp_rw [mask, pack_eq, Tape.Label.mask, dite_eq_left hE, facet]

variable {r B} [LengthComplete R.G]

namespace Ready

variable (h : r.Ready)
include h

omit [Fintype ι] in
lemma slot (i) (B w) :
    Tape.IsSlotKernel ((r.label i).slotK B w) B (r.tape i).mult :=
  (h.phase i).label.slot_laws (h.phase i).tape B w

variable (B) (w : ℝ)

lemma facet_zero : r.facet B w 0 = ⊤ := by
  simp_rw [facet, Pi.zero_apply, (h.slot ..).zero, Mix.top]

lemma facet_profile : r.facet B w (fun _ => B.profile) = ⊥ := by
  simp_rw [facet, (h.slot ..).profile, Mix.bot]

lemma facet_sup (f g) : r.facet B w (f ⊔ g) = r.facet B w f ⊓ r.facet B w g := by
  simp_rw [facet, Pi.sup_apply, (h.slot ..).sup, Mix.inf]

lemma facet_inf (f g) : r.facet B w (f ⊓ g) = r.facet B w f ⊔ r.facet B w g := by
  simp_rw [facet, Pi.inf_apply, (h.slot ..).inf, Mix.sup]

lemma facet_anti : Antitone (r.facet B w) :=
  fun _ _ le => (r.mixer B w).gen.mono fun i => (h.slot ..).anti (le i)

lemma facet_clip (f) :
    r.facet B w (fun i => f i ⊓ B.profile) = r.facet B w f := by
  simp_rw [facet, (h.slot ..).clip]

lemma facet_rank {f g} (le : f ≤ g) (fit : ∀ i, g i ≤ B.profile) :
    rk (r.facet B w f) - rk (r.facet B w g) =
      ∑ i, (r.coeff i).rank * (r.tape i).mult * (g i - f i).mass := by
  rw [facet, facet, Mixer.rank, Mixer.rank, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := h.slot i B (w + r.offset i)
  rw [mul_assoc, ← k.gap_eq_fit ((le i).trans (fit i)) (fit i),
    gap, inf_eq_right.mpr (k.anti (le i)), mul_sub]

variable {E F : Set (TimeGroup G)}
open Set

lemma univ : r.mask B w Set.univ = ⊤ := by
  simp only [r.mask_eq B w .univ, compl_univ, crop_empty]
  exact h.facet_zero ..

lemma empty : r.mask B w ∅ = ⊥ := by
  simp only [r.mask_eq B w .empty, compl_empty, crop_all, h.facet_profile]

lemma inter (e : MeasurableSet E) (d : MeasurableSet F) :
    r.mask B w (E ∩ F) = r.mask B w E ⊓ r.mask B w F := by
  rw [r.mask_eq B w (e.inter d), r.mask_eq B w e, r.mask_eq B w d, ← h.facet_sup]
  congr 1; funext
  rw [Pi.sup_apply, ← crop_union]
  simp only [compl_inter]

lemma union (e : MeasurableSet E) (d : MeasurableSet F) :
    r.mask B w (E ∪ F) = r.mask B w E ⊔ r.mask B w F := by
  rw [r.mask_eq B w (e.union d), r.mask_eq B w e, r.mask_eq B w d, ← h.facet_inf]
  congr 1; funext
  rw [Pi.inf_apply, ← crop_inter]
  simp only [compl_union]

lemma mask_compl (e : MeasurableSet E) :
    IsCompl (r.mask B w E) (r.mask B w Eᶜ) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← h.inter B w e e.compl,
    ← h.union B w e e.compl, inter_compl_self, union_compl_self, h.empty, h.univ]
  exact ⟨rfl,rfl⟩

lemma mask_mono (e : MeasurableSet E) (d : MeasurableSet F) (le : E ⊆ F) :
    r.mask B w E ≤ r.mask B w F := by
  rw [← inf_eq_left, ← h.inter B w e d, inter_eq_self_of_subset_left le]

lemma mask_rank (e : MeasurableSet E) :
    rk (r.mask B w E) = r.weight * (B.profile.restrict e).mass := by
  have k := h.facet_rank B w (fun _ => crop_le B.profile e.compl) (fun _ => le_rfl)
  rw [r.mask_eq B w e]
  simpa only [h.facet_profile, Sb.rk_bot, sub_zero, crop_sub B.profile e, weight,
    Finset.sum_mul] using k

lemma facet_splits (f) : r.Splits B w (r.facet B w f) := by
  intro E e
  rw [r.mask_eq B w e, r.mask_eq B w e.compl, ← h.facet_sup, ← h.facet_sup, ← h.facet_inf]
  congr 1
  funext i
  rw [Pi.inf_apply, Pi.sup_apply, Pi.sup_apply]
  ext z
  by_cases hz : z ∈ E <;> simp [indicator, hz]

lemma splits_top : r.Splits B w ⊤ :=
  h.facet_zero B w ▸ h.facet_splits B w 0

lemma mask_splits (e : MeasurableSet E) : r.Splits B w (r.mask B w E) := by
  rw [r.mask_eq B w e]
  exact h.facet_splits B w _

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
