module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampCage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

import OAI.NumberTheory.Langlands.RankPP.RankExchange

/-!
# Double sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Topology Filter
variable (s : Reed A)

def twinRank (x : r.Pan X) (w v : NNReal) :=
  rk (s.sec v (r.stamp w x))

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [GammaAPI] [HaveDiagLength] [T.ProductLaws]
  [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete]
  [s.Stamped] [s.M.R.IsDense] [s.M.R.FormComplete]

omit [GammaAPI] [s.Stamped] [s.M.R.IsDense] [s.M.R.FormComplete] in
theorem twin_const (ne : r.y ≠ s.y) {x : r.Pan X} (hx : r.Woven x) (w v : NNReal) :
    (T.const r.y).mem (s.sec v (r.stamp w x)) := by
  rw [T.mem_const]
  intro z
  rw [sec, ← A.Γ_actAt ne z v.prop,
    T.mem_const.mp (r.stamp_const w hx) z]

variable [LevelSourceAPI] {x : r.Pan X} {y : s.Pan X} {w v : NNReal}

omit [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete] in
theorem twin_gap (ne : r.y ≠ s.y) {p : Profile T.K}
    (hy : s.Fits p y) (hv : p.mass ≤ v) (f : Profile T.K) :
    gap ((duo T).map (cable (A.tapeWire w) (A.tapeWire v) X).inv (s.sec v (r.stamp w x)))
      (A.hatch r.y w.prop (s.stamp v y) f) ≤ r.loss s w f x y := by
  let e := cable (A.tapeWire w) (A.tapeWire v) X
  have h : s.stamp v (r.targetPan s w f y) =
      (duo T).map e.hom (A.hatch r.y w.prop (s.stamp v y) f) :=
    s.stamp_cage hy hv (k := r.gauze w f) (A.kernel_const ne w.prop f)
  have k := (duo T).gap_map e.inv (s.sec v (r.stamp w x)) (s.stamp v (r.targetPan s w f y))
  have k' := k.trans (s.gap_sec v (hy.cage _) _)
  rw [h, ← PP.map_seq, IsoA.hom_inv, PP.map_aid] at k'
  exact k'

variable [r.Leak s] [(drain A).NeBot]
  {p : Profile T.K} {q : LieQuotient T.K} {G : (duo T).Sub}

theorem twin_mem (ne : r.y ≠ s.y) (h : r.Paired s q G p x y)
    (hw : 0 < (w : ℝ)) (hv : (r.turn s p).mass ≤ v) :
    (duo T).map (cable (A.tapeWire w) (A.tapeWire v) X).inv (s.sec v (r.stamp w x)) ≤
      r.sec w (s.stamp v y) := by
  apply (A.gammaLaws r.y w.prop).le_of_leak
    ((T.const r.y).map _ (r.twin_const s ne h.fits.woven w v))
  intro ε hε
  have t := Leak.dry h w hw
  refine Frequently.filter_mono (Eventually.frequently ?_) (drain_le_thin A)
  filter_upwards [pos A, t.eventually_lt_const hε] with f m k
  rw [div_lt_iff₀ m, mul_comm] at k
  exact lt_of_le_of_lt (r.twin_gap s ne h.symm.fits hv f) k

theorem twin_le (ne : r.y ≠ s.y) (h : r.Paired s q G p x y)
    (hw : 0 < (w : ℝ)) (hv : (r.turn s p).mass ≤ v) :
    r.twinRank s x w v ≤ s.twinRank r y v w := by
  rw [twinRank, ← (duo T).rk_map_iso (cable (A.tapeWire w) (A.tapeWire v) X).symm]
  exact rk_mono (r.twin_mem s ne h hw hv)

theorem twin_eq [s.Leak r] (ne : r.y ≠ s.y) (h : r.Paired s q G p x y)
    (hw : p.mass < w) (hv : (r.turn s p).mass < v) :
    r.twinRank s x w v = s.twinRank r y v w := by
  refine (r.twin_le s ne h (p.mass_nonneg.trans_lt hw) hv.le).antisymm ?_
  apply s.twin_le r ne.symm h.symm ((r.turn s p).mass_nonneg.trans_lt hv)
  rw [turn_turn]
  exact hw.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
