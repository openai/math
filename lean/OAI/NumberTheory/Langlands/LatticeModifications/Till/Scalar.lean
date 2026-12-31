module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard

import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardAdds
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportUtil
import OAI.NumberTheory.Langlands.MassSplit

/-!
# Scalar wardrobe

On the merger, the Ward where a positive scalar acts
invertibly does not depend on scalar size. All marks
are invertible there.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory Collapse Lab
open scoped NNRat

section

variable {σ : Type} {L : Lab σ} {d : Direction L}
    [Module ℚ≥0 d.desk.E]

private lemma dom_pos {p : ℚ≥0} (hp : 0 < p) : Dom d.desk.top (p • d.desk.top) := by
  obtain ⟨n,h⟩ := exists_nat_ge p⁻¹
  have ge : 1 ≤ (n : ℚ≥0) * p := by
    calc
      _ = p⁻¹ * p := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h hp.le
  refine ⟨n,((n : ℚ≥0) * p - 1) • d.desk.top, ?_⟩
  simpa [add_smul,mul_smul,Nat.cast_smul_eq_nsmul] using
    congrArg (· • d.desk.top) (add_tsub_cancel_of_le ge)

/-- Contrast a *fixed* ready till: Ward necessarily sees only zero objects. -/
theorem Ready.zero_of_ward {p : ℚ≥0} (hp : 0 < p) {T : Till d} {dim} (h : T.Ready dim) {X}
    (w : (T.mark (p • d.desk.top)).Ward X) : Limits.IsZero X := by
  obtain ⟨n,_,k⟩ := h.top X
  have r : Mark.Adds T.mark := h.law.add
  obtain ⟨⟨_,s⟩,_⟩ := r.retract ((Dom.nsmul n _).trans (dom_pos hp)) w
  rw [k,Limits.zero_comp] at s
  exact (Limits.IsZero.iff_id_eq_zero X).mpr s.symm

end

namespace League

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    {U : UFrame I} {T : I → Till d} {dim : ℕ}
    [BookLaw] [Price.InitialAPI]

private lemma ward_dom (v : League U T dim) {a b} (h : Dom a b) {X}
    (w : (arrow U T b).Ward X) : (arrow U T a).Ward X := by
  have r : Mark.Adds (arrow U T) := by
    have z := v.crew.stock.inPrint
    refine Mark.Trace.adds ?_ z.valid v.lift (v.valid.mono fun _ q => q.law.add)
    let := z.valid.pre_stable
    exact ⟨this,(hall U T).bup.q.exact,fun x j => z.valid.verdier.isZero_iff.mpr (z.thin x j)⟩
  -- As in WardShift.
  let P := (merger U T).P.price d.cone.base
  obtain ⟨⟨g,s⟩,i,j,k⟩ := r.retract h w
  obtain ⟨Z,_,t⟩ := (merger U T).C.triCat.cone ((arrow U T a).arrow X)
  obtain ⟨e,_⟩ := t.iso_biprod s
  have l := P.mass_le_of_retract ⟨i,j,k⟩
  rw [P.mass_iso e,P.mass_biprod] at l
  exact t.iso₁ (P.mass_eq_zero_iff.mp (by linarith [P.mass_nonneg Z]))

theorem ward_all (v : League U T dim) {X}
    (w : (arrow U T d.desk.top).Ward X) (a) : (arrow U T a).Ward X :=
  ward_dom v (d.desk.dom_top _) w

theorem ward_scalar [Module ℚ≥0 d.desk.E] (v : League U T dim)
    {p : ℚ≥0} (hp : 0 < p) (X) :
    (arrow U T (p • d.desk.top)).Ward X ↔ (arrow U T d.desk.top).Ward X := by
  refine ⟨ward_dom v ?_, fun h => v.ward_all h _⟩
  exact dom_pos hp

end OAI.NumberTheory.Langlands.LatticeModifications.Till.League
