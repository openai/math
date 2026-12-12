module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Transfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Quasilinearization
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition

/-!
# Metric consequences and saturation

Transfer API (`FullBand.Core`) via full bands and LimitStates.
Following *Arithmetic estimates* and *p-adic Schanuel*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open Filter Topology LimitStates
open scoped Alphabet

variable [Digit] [Core] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]

variable (a b c d : FullBand B t I)

lemma sq_self : a.sq a = 0 := by
  rw [← B.below_zero, ← full_sq, Obj.sq_self]

lemma sq_comm : a.sq b = b.sq a := by
  rw [← B.below_eq, ← full_sq, ← full_sq, Obj.sq_comm]

lemma sq_nonneg : 0 ≤ a.sq b := by
  rw [← B.below_le, ← full_sq, map_zero]; exact Obj.sq_ge_zero ..

lemma sq_le : a.sq b ≤ algebraMap ℝ _ t.width * (a.D b + b.D a) := by
  rw [← B.below_le, ← full_sq, Batch.below_real_mul, map_add, ← full_D, ← full_D]
  exact a.full_band.sq_le b.full_band

lemma sq_triangle : a.sq c ≤ 2 * (a.sq b + b.sq c) := by
  rw [← B.below_le, ← full_sq, two_mul, map_add, map_add, ← full_sq, ← full_sq, ← two_mul]
  exact Obj.sq_triangle ..

lemma sq_quad : a.sq d + b.sq c ≤ a.sq c + b.sq d + a.sq b + c.sq d := by
  rw [← B.below_le]
  simp only [map_add, ← full_sq]
  exact Obj.sq_quad ..

lemma sq_opposite : b.sq (a ⊔ b) = (a ⊓ b).sq a := by
  rw [← B.below_eq, ← full_sq, ← full_sq, full_sup, full_inf, Obj.sq_opposite]

lemma sq_via_inf : a.sq b = (a ⊓ b).sq a + (a ⊓ b).sq b := by
  rw [← B.below_eq, map_add, ← full_sq, ← full_sq, ← full_sq, full_inf, Obj.sq_via_inf]

lemma sq_via_sup : a.sq b = a.sq (a ⊔ b) + b.sq (a ⊔ b) := by
  rw [← B.below_eq, map_add, ← full_sq, ← full_sq, ← full_sq, full_sup, Obj.sq_via_sup]

lemma sq_diagonal : (a ⊓ b).sq (a ⊔ b) = a.sq b := by
  rw [← B.below_eq, ← full_sq, ← full_sq, full_inf, full_sup, Obj.sq_diagonal]

lemma D_comparator :
    (a ⊓ b).D (c ⊓ d) + (a ⊔ b).D (c ⊔ d) ≤ a.D c + b.D d := by
  rw [← B.below_le]
  simp only [map_add, ← full_D, full_inf, full_sup]
  exact Obj.D_comparator ..

variable {a b c d}

lemma sq_le_of_le (h : a ≤ b) : a.sq b ≤ algebraMap ℝ _ t.width * (b.length - a.length) := by
  simpa only [le_iff.mp h, zero_add, D_of_le h] using a.sq_le b

lemma sq_monge (h : a ≤ b) (k : c ≤ d) : a.sq c + b.sq d ≤ a.sq d + b.sq c := by
  rw [← B.below_le]
  simp only [map_add, ← full_sq]
  exact Obj.sq_monge h k

lemma sq_via (h : a ≤ b) (k : b ≤ c) : a.sq b + b.sq c ≤ a.sq c := by
  rw [← B.below_le]
  simp only [map_add, ← full_sq]
  exact Obj.sq_via h k

namespace Local

lemma refl (a : FullBand B t I) : a.Local a := ⟨0, by simp⟩

omit [B.VanishingBatch] in
lemma symm (h : a.Local b) : b.Local a := by
  simpa only [Local, add_comm] using h

lemma trans (h : a.Local b) (k : b.Local c) : a.Local c := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨r + s, ?_⟩
  rw [map_add]
  exact (add_le_add (D_triangle a b c) (D_triangle c b a)).trans (by
    rw [add_comm (D c b), add_add_add_comm]
    exact add_le_add hr hs)

lemma iff_of_le (h : a ≤ b) :
    a.Local b ↔ ∃ c : ℝ, b.length - a.length ≤ algebraMap ℝ _ c := by
  rw [Local]
  simp only [le_iff.mp h, zero_add, D_of_le h]

lemma of_mem (h : a.Local b) (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) : c.Local d := by
  suffices p : ∀ x ∈ Set.Icc a b, a.Local x from (p c hc).symm.trans (p d hd)
  rintro x ⟨hl,hr⟩
  obtain ⟨r, hr'⟩ := (iff_of_le (hl.trans hr)).mp h
  exact (iff_of_le hl).mpr ⟨_, (sub_le_sub_right (length_mono hr) _).trans hr'⟩

lemma diagonal : (a ⊓ b).Local (a ⊔ b) ↔ a.Local b := by
  rw [iff_of_le inf_le_sup, length_sup, length_inf, Local]
  refine exists_congr fun _ => ?_
  have : b.D a = a.D b - (a.length - b.length) := by rw [← D_sub]; abel
  rw [this]
  refine iff_of_eq (congrArg (· ≤ _) ?_)
  abel

lemma opposite : (a ⊓ b).Local a ↔ b.Local (a ⊔ b) := by
  rw [iff_of_le inf_le_left, iff_of_le le_sup_right, ← D_via_inf, ← D_via_sup]

lemma opposite' : (a ⊓ b).Local b ↔ a.Local (a ⊔ b) := by
  rw [inf_comm, sup_comm, opposite]

lemma inf (h : a.Local c) (k : b.Local d) : (a ⊓ b).Local (c ⊓ d) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨r + s, ?_⟩
  rw [map_add]
  linarith only [hr,hs,D_comparator a b c d,D_comparator c d a b,
    D_nonneg (a ⊔ b) (c ⊔ d), D_nonneg (c ⊔ d) (a ⊔ b)]

lemma sup (h : a.Local c) (k : b.Local d) : (a ⊔ b).Local (c ⊔ d) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨r + s, ?_⟩
  rw [map_add]
  linarith only [hr,hs,D_comparator a b c d,D_comparator c d a b,
    D_nonneg (a ⊓ b) (c ⊓ d), D_nonneg (c ⊓ d) (a ⊓ b)]

end Local

namespace Saturated

lemma of_sq_ge (h : a ≤ b) (k : a.Local b)
    (p : algebraMap ℝ _ t.width * (b.length - a.length) ≤ a.sq b) : a.Saturated b :=
  ⟨h,k,(sq_le_of_le h).antisymm p⟩

lemma refl (a : FullBand B t I) : a.Saturated a :=
  ⟨le_rfl, .refl a, by rw [sq_self, sub_self, mul_zero]⟩

lemma trans (h : a.Saturated b) (k : b.Saturated c) : a.Saturated c := by
  refine of_sq_ge (h.le.trans k.le) (h.finite.trans k.finite) ?_
  refine le_trans ?_ (sq_via h.le k.le)
  rw [h.sq, k.sq, ← mul_add, add_comm, sub_add_sub_cancel]

lemma opposite : (a ⊓ b).Saturated a ↔ b.Saturated (a ⊔ b) := by
  constructor
  · intro h
    refine ⟨le_sup_right, Local.opposite.mp h.finite, ?_⟩
    rw [sq_opposite, h.sq, ← D_via_sup, ← D_via_inf]
  · intro h
    refine ⟨inf_le_left, Local.opposite.mpr h.finite, ?_⟩
    rw [← sq_opposite, h.sq, ← D_via_sup, ← D_via_inf]

lemma opposite' : (a ⊓ b).Saturated b ↔ a.Saturated (a ⊔ b) := by
  rw [inf_comm, sup_comm, opposite]

lemma diagonal_iff :
    (a ⊓ b).Saturated (a ⊔ b) ↔
      a.Local b ∧ a.sq b = algebraMap ℝ _ t.width * (a.D b + b.D a) := by
  have eq : a.D b + b.D a = (a ⊔ b).length - (a ⊓ b).length := by
    rw [D_via_sup, D_via_inf, inf_comm, sub_add_sub_cancel]
  rw [← Local.diagonal, ← sq_diagonal, eq]
  exact ⟨fun h => ⟨h.finite,h.sq⟩, fun h => ⟨inf_le_sup,h.1,h.2⟩⟩

lemma left (h : (a ⊓ b).Saturated (a ⊔ b)) : (a ⊓ b).Saturated a := by
  refine of_sq_ge inf_le_left (h.finite.of_mem (Set.left_mem_Icc.mpr h.le)
    ⟨inf_le_left,le_sup_left⟩) ?_
  have h' := (diagonal_iff.mp h).2
  rw [sq_via_inf, mul_add, D_via_inf, D_via_inf b, inf_comm b] at h'
  exact le_of_add_le_add_right (h'.symm.trans_le (add_le_add le_rfl (sq_le_of_le inf_le_right)))

lemma right (h : (a ⊓ b).Saturated (a ⊔ b)) : (a ⊓ b).Saturated b := by
  rw [inf_comm] at h ⊢
  rw [sup_comm] at h
  exact left h

end Saturated

namespace Local

lemma lift_D (h : a.Local b) : algebraMap ℝ _ (a.D b).toReal = a.D b := by
  obtain ⟨r, hr⟩ := h
  have hlo : algebraMap ℝ _ 0 ≤ a.D b := (map_zero _).trans_le (D_nonneg ..)
  have hhi := (le_add_of_nonneg_right (D_nonneg ..)).trans hr
  exact (trim_bounded hlo hhi).symm

lemma lift_length_sub (h : a.Local b) :
    algebraMap ℝ _ (a.length - b.length).toReal = a.length - b.length := by
  have :
      algebraMap ℝ _ ((a.D b).toReal - (b.D a).toReal) = a.length - b.length := by
    rw [map_sub, h.lift_D, h.symm.lift_D, D_sub]
  rw [← this, Ht.toReal_ofReal]

lemma lift_sq (h : a.Local b) : algebraMap ℝ _ (a.sq b).toReal = a.sq b := by
  have hlo : algebraMap ℝ _ 0 ≤ a.sq b := (map_zero _).trans_le (sq_nonneg ..)
  have hhi : a.sq b ≤ algebraMap ℝ _ (t.width * ((a.D b).toReal + (b.D a).toReal)) := by
    rw [map_mul, map_add, h.lift_D, h.symm.lift_D]; exact sq_le ..
  exact (trim_bounded hlo hhi).symm

end Local

section

variable {P : Type} [Fintype P] [DecidableEq P] {g : α → Matrix P P ℝ}

lemma local_act (hg : ∀ᶠ i in B.U, IsUnit (g i)) (x y : FullBand B t P) :
    (x.act g).Local (y.act g) ↔ x.Local y := by
  simp only [Local, D_act hg]

lemma saturated_act (hg : ∀ᶠ i in B.U, IsUnit (g i)) (x y : FullBand B t P) :
    (x.act g).Saturated (y.act g) ↔ x.Saturated y := by
  constructor
  · intro h
    refine ⟨(act_le_act hg).mp h.le, (local_act hg _ _).mp h.finite, ?_⟩
    simpa only [sq_act hg, length_act hg, sub_sub_sub_cancel_right] using h.sq
  · intro h
    refine ⟨(act_le_act hg).mpr h.le, (local_act hg _ _).mpr h.finite, ?_⟩
    rw [sq_act hg, length_act hg, length_act hg, sub_sub_sub_cancel_right, h.sq]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open LimitStates

/-- Further transfer API: propagation of purity along saturated edges
and converse. -/
class FullBand.Propagation : Prop extends FullBand.Core where
  pure_iff [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]
    {a b : FullBand B t I} (h : a.Saturated b) : a.Pure ↔ b.Pure
  saturated [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]
    {a b : FullBand B t I} (ha : a.Pure) (hb : b.Pure) (h : a ≤ b) (hf : a.Local b) : a.Saturated b

namespace FullBand.Saturated
export Propagation (pure_iff)
end FullBand.Saturated

namespace FullBand.Pure
export Propagation (saturated)
end FullBand.Pure

variable [Digit] [FullBand.Core] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

lemma Grid.Step.saturated {positive : Bool} {a b : ComplexBand B t Unit} (h : Grid.Step positive a b) :
    a.Saturated b := by
  refine ⟨h.le, (FullBand.Local.iff_of_le h.le).mpr ⟨_,h.length.le⟩, ?_⟩
  rw [h.length, h.sq, pow_two, map_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds
