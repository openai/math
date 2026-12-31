module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.JSum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.Echo

/-! # Marking integral formula -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall AG AG.Space MeasureTheory
set_option autoImplicit false

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E]
  [PostmarkAPI R.p R.k R.n R.E] [R.Valid]
  [AG.Orientation R.k] [FlatBasic R.k] [CycleAPI R.k] [ChowPointAPI R.k]
  {a : ℕ}

lemma add_up_echo {D : Setting R} (C : Canvas D)
    {w : List (Step R.n R.E)} (m : Corr R.p R.k w [])
    (x : Op (bounded R.p R.k R.σ w a).toPt)
    {r} (h : Pegged (fun ζ : Pegs R.toGround a => ζ.weight (bounded.act m x)) r)
    (u) (d : D.D) :
    let g j := (C.rep j u).val d * r j
    Integrable g R.toGround.Haar ∧
      (C.echo (MarkCH.act C.rep m (MarkCH.inject C.rep x u))).val d =
        ∫ j, g j ∂R.toGround.Haar := by
  have : Finite (Pegs R.toGround a) := PostmarkAPI.finite ..
  let := Fintype.ofFinite (Pegs R.toGround a)
  choose j hj using fun ζ : Pegs R.toGround a => PostmarkAPI.exists_seal ζ
  obtain ⟨i,s⟩ := h.add_up _ (C.listen_rep_continuous d u) j hj
  refine ⟨i, Eq.trans ?_ s.symm⟩
  rw [C.pairing m x u j hj d]
  simp_rw [map_mul]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

