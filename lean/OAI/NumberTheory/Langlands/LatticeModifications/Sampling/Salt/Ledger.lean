module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Sensor
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Image
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper.Reap

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open GD GD.Pixel
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [S.BedAPI] [Cup.API R.k] [ECyAPI R.k]
  {C : Coast D O σ d} {ω : Brine D} {ν : D.Trace}
  {H : Hasse C.s d} {k : Ledger H C.r}

lemma ledger (h : Spring C) (t : Scoop C ω ν) (ex : Extends ω ν)
    (r : Readable t) (a : Audit k) :
    k.total ω ≠ ⊤ ∧ H.line ∈ Cup.port _ ∧
      (k.total ω).toReal = t.area (List.replicate d H.line) := by
  have hm := t.good h
  obtain ⟨fin,eq⟩ := real_cost a ex hm
  refine ⟨fin,a.port,eq.trans (Eq.symm ?_)⟩
  have hy := h.firm.sp
  have ha := special_airy hy
  have laws := t.rules.valid.laws
  rw [Scoop.area,k.proper.reap _ laws.toCuts hy ha t.stage a.port, Ledger.integral]
  refine congrArg (H.q ^ d * ·) ?_
  have st := (stage_narrow hy ha (H.sub d)).comp t.stage
  conv => lhs; rw [← k.ribbon.sum_push hy k.proper.dim_last (k.proper.harvest t.z), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m := a.imprint t.z t.wet i
  have g := stage_narrow hy ha (k.ribbon.le i)
  refine (laws.push st k.proper.dim_last g.charted m.dim g.proper _
    (cart_down hy ha (k.ribbon.le i)) (ls := []) (by simp) _).trans ?_
  have hp := (k.ribbon.le i).trans (H.sub d)
  have cell := Cell.piece hy k.proper.dim_last k.ribbon i
  obtain ⟨x,v,e,hx⟩ := m.issue
  refine ((r.finish hp m.dim cell.irred).2 x v e
    (ECy.pull (k.ribbon.base i) (k.proper.harvest t.z))).trans ?_
  have loc := hm x (le_iff.mp hp (e ▸ (k.ribbon.piece i).mem (point v ⊥)))
  rw [Setting.weight,hx.1,hx.2,ex _ (x.event_clopen _) loc,m.reading]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
