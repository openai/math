module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Regular labels: extending action and pushing to quotient. -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
    {G H : Type*} [Group G] [Group H] [MeasurableSpace G]
    {a a' : S.SubRightAct G} {m : S.Label X G}

theorem RegularLabel.extendAction (hm : a.RegularLabel m) (h : a ≤ a') :
    a'.RegularLabel m where
  pos := hm.pos
  hasLabel := hm.hasLabel.mono h.1
  eval_cell g D := (h.2 g (hm.hasLabel D)).symm.trans (hm.eval_cell g D)

variable [MeasurableSpace H] [MeasurableMul H]
    {f : G →* H} {b : S.SubRightAct H}

private theorem meas_shift (g : H) {D : Set H} :
    MeasurableSet ((· * g⁻¹) ⁻¹' D) ↔ MeasurableSet D :=
  (MeasurableEquiv.mulRight g⁻¹).measurableSet_preimage

theorem RegularLabel.onQuotient (hm : a.RegularLabel m)
    (hq : a.QuotientAction b f) (hf : Measurable f) : b.RegularLabel (m.map f hf) := by
  let n := m.map f hf
  have shift (g : G) (D : Set H) :
      a.eval g (n.cell D) = n.cell ((· * (f g)⁻¹) ⁻¹' D) := by
    by_cases h : MeasurableSet D
    · rw [Meter.cell_map _ h, Meter.cell_map _ ((meas_shift _).mpr h), hm.eval_cell]
      congr 1
      ext
      simp only [Set.mem_preimage, map_mul, map_inv]
    · rw [n.cell_not_meas h, n.cell_not_meas (mt (meas_shift _).mp h), eval_bot]
  have mem (D : Set H) : b.sub.mem (n.cell D) := by
    by_cases h : MeasurableSet D
    · rw [← hq.fix_ker, mem_fix]
      refine ⟨?_, fun g (hg : f g = 1) => ?_⟩
      · rw [Meter.cell_map _ h]
        exact hm.hasLabel _
      · simp [shift, hg]
    · rw [n.cell_not_meas h]
      exact b.sub.bot
  refine ⟨hm.pos, mem, ?_⟩
  intro h D
  obtain ⟨g, rfl⟩ := hq.surjective h
  exact (hq.eval g (mem D)).symm.trans (shift g D)

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
