module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.BlochKato.World.Glass
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.BlochKato.World.Spec

/-! Through the looking glass: transfer evaluated specialization gaps. -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

section
variable {R S : Arith}

private lemma Port.sp_gap [R.Ambient] [Port.Observe] {A B : R.Bundle} (p : BPort A B)
    (ha : 0 < A.rank) {v : R.Place} (s : Specialization v) [s.Good]
    (a b : ℝ) (e : v.Eval) (X Y : A.Cut) :
    e.gap (s.sp a b B (p.cut X)) (s.sp a b B (p.cut Y)) =
      (B.rank / A.rank) * e.gap (s.sp a b A X) (s.sp a b A Y) := by
  have k := Port.Observe.len_sup_cut p ha s a b e
  rw [e.gap_eq (v.isLocal_reduce ..),e.gap_eq (v.isLocal_reduce ..),k,mul_sub]
  congr 1
  simpa only [sup_idem] using k Y Y

namespace ArithmeticIntersections.Arith.Map

open _root_.MeasureTheory
open scoped Ac

variable [EvalMPAPI] (m : Map R S) {v : R.Place} {w : S.Place}

private lemma onto (h : m.place v = w) : Function.Surjective (m.eval v w) := by
  have op := (isCompact_range (m.continuous_eval v w)).isClosed.isOpen_compl
  intro e
  by_contra ne
  have pos := op.measure_pos v.law ⟨e,ne⟩
  rw [← (m.eval_mp h).measure_preimage op.measurableSet.nullMeasurableSet] at pos
  simp at pos

private lemma image_gap (h : m.place v = w) (e : w.Eval)
    {X : R.C} {Y : S.C} (i : IsoA (m.c X) Y) (U V : Sb X) :
    e.gap (i.hom.push (m.c.sub U)) (i.hom.push (m.c.sub V)) =
      (m.eval v w e).gap U V := by
  have len (p : Sb X) :
      (m.eval v w e).len p.obj = e.len (i.hom.push (m.c.sub p)).obj := by
    rw [m.eval_len h]
    have k := (m.exactC.map_monic p.incl_monic).seq i.hom_monic
    exact e.isState.iso (k.iso (Sb.incl_monic _) (by rw [Mor.range_seq, Sb.range_incl]; rfl))
  rw [Place.Eval.gap,← i.hom_monic.push_inf,← m.exactC.sub_inf,← len,← len]
  rfl

private lemma spec_gap [R.IsDense] (h : m.place v = w) (e : w.Eval)
    (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]
    (a b : ℝ) (A : R.Bundle) (X Y : A.Cut) :
    e.gap (t.sp a b (m.bundle A) (m.g.sub X)) (t.sp a b (m.bundle A) (m.g.sub Y)) =
      (m.eval v w e).gap (s.sp a b A X) (s.sp a b A Y) := by
  rw [m.carriesSpec_of_dense h s t,m.carriesSpec_of_dense h s t]
  exact m.image_gap h e (m.reduceIso h a b A.obj) _ _

end ArithmeticIntersections.Arith.Map
end

namespace BlochKato.World
open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R}

private lemma glass {W : World C k B E r s}
    [EvalMPAPI] [Port.Observe]
    [E.R.Ambient] [E.R.IsDense] [W.mega.S.Ambient]
    (hv : W.Aligned) (hr : B.Dual E r) (p : Nat.Primes)
    (e : B.P.Eval p) (u : (W.portPlace p).Eval)
    (matchup : (hr.prime p).Matches e (W.mega.m.eval _ _ u)) :
    W.Glass p e u := by
  let t := (hr.prime p).spec (B.P.spec p)
  have : (B.P.spec p).Good := hv.tape.places.spec (hv.uses p)
  intro P a b _
  let A := W.film P
  let Y := W.bank.obj (Word.leaf P.wire.tag)
  have ha : 0 < (r.bundle A).rank := by
    rw [r.rank_bundle,hv.tape.rank P.size_pos.le]
    exact mul_pos hv.tape.mult_pos P.size_pos
  have hy : 0 < (W.mega.m.bundle Y).rank := by
    change 0 < W.mega.S.rank (W.mega.m.g Y.gen)
    rw [W.mega.m.rank_eq]
    exact W.bank.pos _
  refine ⟨W.mega.hub.rank / (W.mega.m.bundle Y).rank *
    (Y.rank / (r.bundle A).rank),fun x y => ?_⟩
  unfold spill launch
  rw [W.full.repCut_putCut,W.full.repCut_putCut,
      (W.mega.land _).sp_gap hy, W.mega.m.spec_gap rfl u t, (W.tap P).sp_gap ha]
  let k := (hr.prime p).windowCut_sp (B.P.spec p) (neg_add_cancel b) (neg_add_cancel a)
  rw [← k,← k,matchup.gap_windowCut,mul_assoc]

lemma Aligned.glassCover {W : World C k B E r s}
    [EvalSimplex] [EvalMPAPI] [Port.Observe]
    [E.R.Ambient] [E.R.IsDense] [W.mega.S.Ambient]
    (hv : W.Aligned) (hr : B.Dual E r) (p : Nat.Primes) :
    W.GlassCover p where
  front e := by
    obtain ⟨u,k⟩ := W.mega.m.onto rfl ((hr.prime p).eval e)
    exact ⟨u,glass hv hr p e u ((hr.prime p).matches_iff.mpr k.symm)⟩
  back u := ⟨_,glass hv hr p _ u ((hr.prime p).symm.matches_eval _).symm⟩

end BlochKato.World
end OAI.NumberTheory.Langlands
