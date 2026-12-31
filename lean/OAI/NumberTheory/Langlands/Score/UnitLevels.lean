module

public import OAI.NumberTheory.Langlands.Score.Positive

/-!
# Positive level scores clipped to the unit interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open Set Filter Topology

variable {L : Type*} [CompleteLattice L] {f : ℝ → L} {t : ℝ}

def unitPieces (f : ℝ → L) (t : ℝ) : L :=
  if t ≤ 1 then f t else ⊥

/-- The least nonnegative score with lower bounds through unit duration. -/
def ofUnit (f : ℝ → L) : Score L := ofPositive (unitPieces f)

theorem ofUnit_range (f : ℝ → L) : (ofUnit f).InRange 0 1 :=
  ofPositive_range zero_le_one fun _ ht => ite_eq_right ht.not_ge

theorem unitPieces_tail : ∀ᶠ t in atTop, unitPieces f t = ⊥ :=
  (eventually_gt_atTop _).mono fun _ ht => ite_eq_right ht.not_ge

theorem le_ge_ofUnit (ht : t ≤ 1) : f t ≤ (ofUnit f).ge t :=
  (show _ = unitPieces f t from (ite_eq_left ht).symm).trans_le
    (le_ge_ofPositive unitPieces_tail)

theorem ofUnit_le {x : Score L} (hx : 0 ≤ x) (hf : ∀ t ∈ Ioc (0:ℝ) 1, f t ≤ x.ge t) :
    ofUnit f ≤ x :=
  ofPositive_le hx fun t ht => by
    unfold unitPieces
    split
    · exact hf t ⟨ht, ‹_›⟩
    · exact bot_le

theorem ofUnit_mono {g : ℝ → L} (h : ∀ t ∈ Ioc (0:ℝ) 1, f t ≤ g t) :
    ofUnit f ≤ ofUnit g :=
  ofUnit_le (ofUnit_range _).1 fun t ht => (h t ht).trans (le_ge_ofUnit ht.2)

variable [Ranked L]

structure UnitLevels (f : ℝ → L) : Prop where
  anti : AntitoneOn f (Icc 0 1)
  cont : ContinuousOn (fun t => rk (f t)) (Icc 0 1)

theorem UnitLevels.pieces (h : UnitLevels f) : AntitoneOn (unitPieces f) (Ici 0) := by
  intro s hs t ht hst
  by_cases h1 : t ≤ 1
  · rw [unitPieces, ite_eq_left h1, unitPieces, ite_eq_left (hst.trans h1)]
    exact h.anti ⟨hs, hst.trans h1⟩ ⟨ht, h1⟩ hst
  · rw [unitPieces, ite_eq_right h1]
    exact bot_le

theorem UnitLevels.cont_pieces (h : UnitLevels f) :
    ContinuousOn (fun t => rk (unitPieces f t)) (Icc 0 1) :=
  h.cont.congr fun _ ht => congrArg _ (ite_eq_left ht.2)

theorem UnitLevels.ge (h : UnitLevels f) (ht : t ∈ Ioc (0:ℝ) 1) :
    (ofUnit f).ge t = f t := by
  rw [ofUnit, ge_ofPositive_eq unitPieces_tail h.pieces ht.1]
  · exact ite_eq_left ht.2
  · refine (h.cont_pieces t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht.1)] with s hs hp
    exact ⟨hp, (le_of_lt hs).trans ht.2⟩

theorem UnitLevels.gt (h : UnitLevels f) (ht : t ∈ Ico (0:ℝ) 1) :
    (ofUnit f).gt t = f t := by
  rw [ofUnit, gt_ofPositive_eq unitPieces_tail h.pieces ht.1]
  · exact ite_eq_left ht.2.le
  · refine (h.cont_pieces t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2)] with s hs hp
    exact ⟨ht.1.trans (le_of_lt hs), hp⟩

end OAI.NumberTheory.Langlands.Score
