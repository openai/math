module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatMaker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Native horizontal seat via based embedding -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [S.NeutralTensor] {F : TFun S.N R.B}

/-- If the wires realize as the neutrals of an ambient arithmetic,
they already suffice as horizontal category. -/
theorem native_good (m : BasedMap F S.nInclT) : (native F).Good := by
  let s := native F
  let ai : AI (s.i.toAF.seq m.c) S.nObj := m.cAI
  let ag : AI (s.g.toAF.seq m.g) S.nGen := m.gAI
  have hi : s.i.Exact := (S.exact_nObj.of_iso ai.symm).of_seq m.faithfulC
  have h₁ := (S.faithful_nObj.of_iso ai.symm).of_seq
  have h₂ := (S.full_nObj.of_iso ai.symm).of_seq m.faithfulC
  apply good_of_i s _ _ hi h₁ h₂
  · have h := (AF.scales_one_iff.mpr ⟨S.exact_nGen, fun _ => rfl⟩).of_iso ag.symm
    exact h.of_seq_one (AF.scales_one_iff.mpr ⟨m.exactG, m.rank_eq⟩)
  · intro X u hu
    let i := ai.app X
    obtain ⟨x, hx⟩ := exists_nObj_sub (m.c.subVia i u) (by
      rw [m.dilates.deg_sub, hu, one_mul])
    refine ⟨x, m.faithfulC.subVia_injective i ?_⟩
    rw [← hx, AF.subVia, ← hi.seq_sub]
    exact ai.push_sub x
  · exact fun X => ⟨X, X, aid X, aid X, (Mor.IsIso.aid _).monic, (Mor.IsIso.aid _).epic⟩
  · exact fun X => m.dilates.of_neutral _ (S.ofN X) (ai.app X) (S.neutral_ofN X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
