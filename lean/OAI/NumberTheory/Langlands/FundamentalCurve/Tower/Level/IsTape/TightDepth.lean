module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactPrimeBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTerminal

/-! Depth bounds on tight slots. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [HaveCompactRead] [HaveCanSpec] [ChamberGrade]

lemma pre_tight_mark {v} (hq : q ∈ t.uses) (hv : some q ≠ v)
    (e : (B.compact v).Eval) (d a : ℝ) (hf : f.mass ≤ w) :
    (L.evalRead v e d).pre (hl.rad q f.tightWidth w)
      ((L.evalRead v e d).sp (hl.kernel w f) ⊔ (L.evalRead v e d).mark a _) =
      (L.evalRead v e d).mark a _ := by
  obtain ⟨i⟩ := e.segment d a
  have e' := congrArg i.up ((hl.skid_eval hq hv e _).pre_tight hf)
  change i.up ((e.chamber _ _).pre (B.R.nInclT.map _)
    (e.atSp (B.compact v).canSpec _ _ (L.D.sub.incl _))) = i.up ⊥ at e'
  rw [i.bot, i.pre, i.atSp] at e'
  exact e'

variable [HaveMixed] [HaveTapeDepth]

lemma depth (hq : q ∈ t.uses) (hp : p ∈ t.uses) (hne : q ≠ p)
    (e : (B.compact (some p)).Eval) (d : ℝ) :
    hl.EndomDepth q p (L.evalRead (some p) e d) := by
  have hv : some q ≠ some p := by simpa
  let P := L.evalRead (some p) e d
  have E (f : Profile L.K) (s : ℝ) : P.ran (P.sp (hl.endom q p f s)) =
      P.pre (hl.rad q f.tightWidth (f.tightWidth + s.toNNReal))
        (P.sp (hl.kernel _ f) ⊔ P.map (hl.rad p f.tightWidth _) ⊤) :=
    (congrArg P.ran ((hl.skid_eval hq hv e d).endom_sp p f s)).trans (ran_link ..)
  constructor
  · intro A f hf s hs
    have le : f.tightWidth ≤ f.tightWidth + s.toNNReal := le_self_add
    have h := hl.compact_lower hp e d hf le le
    rw [NNReal.coe_add, Real.coe_toNNReal _ hs, add_sub_cancel_left] at h
    rw [E, ← hl.pre_tight_mark hq hv e d _ (f := f) le]
    exact P.toPP.pre_mono _ (sup_le le_sup_left h)
  · intro A f hf s hs
    have le : f.tightWidth ≤ f.tightWidth + s.toNNReal := le_self_add
    have h := hl.compact_upper hp e d hf le le_rfl
    rw [NNReal.coe_add, Real.coe_toNNReal _ hs, add_sub_cancel_left] at h
    rw [E]
    exact (P.toPP.map_le_iff ..).mp (((P.mark _).stable _).trans h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
