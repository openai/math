module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Fold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader.ReaderPlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! Point prices on rational inputs reduce to PP scores without cut inputs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Watch Filter Topology

variable {R : Arith} {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}
  (F : AF C R.B) (t : PPTrial V J X)

def box (P : PointFunctor R) : RankPP R.B :=
  (R.obj.seq P.F.toAF).rankPP

set_option backward.isDefEq.respectTransparency.types false in
lemma box_len (P : PointFunctor R) (w : Arrow R.B) :
    w.len (box P) = R.rank (R.gen w.Y) - P.point (R.obj.map w.f).range.quot := by
  rw [show R.rank (R.gen w.Y) = P.point (R.obj w.Y) from
    (Bundle.rank_eq_rk _).trans (P.point.apply_bundle _).symm]
  exact ((R.obj.seq P.F.toAF).ppLength_rank _ _).trans (P.rk_map (R.obj.map w.f))

variable {y : Inputs F V} (hy : Rational F y)

def witness : ∀ Y, V Y → Input (F Y) :=
  fun Y i => {
    X := (hy Y i).subbundle
    f := (Bundle.sat (F Y) (y Y i)).incl
    bundle := by
      change IsBundle (Bundle.sat _ _).incl.range.quot
      rw [Sb.range_incl]
      exact (hy Y i).isSat.2
  }

lemma witness_cut (Y i) : (witness F hy Y i).cut = y Y i := by
  change ((hy Y i).subbundle.map (F Y) (Bundle.sat (F Y) (y Y i)).incl).range = _
  rw [(hy Y i).subbundle_map, Sb.range_incl]

def bill : Marked J (F X) :=
  Reader.castTerm F t (witness F hy) id

lemma pointPrice_rational (P : PointFunctor R) (c : J → Bool) :
    pointPrice F t P y c = score (plain (bill F t hy) c) (box P) := by
  rw [score, shape_plain, bill, Reader.castTerm, eval_replace, pointPrice, PPTerm.read]
  refine congrArg (box P).len.val ?_
  congr 1
  funext Y i; cases i with
  | inl j => exact (Mor.push_top (P.F.map (Bundle.sat (F Y) (y Y j)).incl)).symm
  | inr => rfl

lemma genericPrice_rational (c : J → Bool) :
    genericPrice F t y c = score (plain (bill F t hy) c) R.gen.rankPP := by
  rw [score, shape_plain, bill, Reader.castTerm, eval_replace, genericPrice, PPTerm.read]
  refine congrArg R.gen.rankPP.len.val ?_
  congr 1
  funext Y i; cases i with
  | inl j =>
    exact (witness_cut F hy Y j).symm.trans (Mor.push_top _).symm
  | inr => rfl

include hy in
lemma pointPrice_generic [RangeAPI] (c : J → Bool) :
    pointPrice F t (PointFunctor.generic R) y c = genericPrice F t y c := by
  obtain ⟨a, b, e⟩ := RangeAPI.formula (plain (bill F t hy) c)
  rw [pointPrice_rational F t hy, genericPrice_rational F t hy, score, shape, score, shape,
    e, e, box_len, box_len, a.gen_len, b.gen_len]
  rfl

lemma continuous_genericPrice (c) :
    Continuous fun y => genericPrice F t y c := by
  rw [continuous_iff_continuousAt]; intro y
  refine (continuous_rk.tendsto _).comp
    (tendsto_eval t (S := (F.seq R.gen).rankPP) (l := 𝓝 y)
      (x := fun z {_} => Sum.elim (z _) (fun j => if c j then ⊤ else ⊥))
      (y := Sum.elim (y _) (fun j => if c j then ⊤ else ⊥)) ?_)
  rintro Y (i | j)
  · exact ((continuous_apply i).comp (continuous_apply Y)).tendsto _
  · exact tendsto_const_nhds

lemma dense_rational [R.IsDense] :
    Dense {y : Inputs F V | Rational F y} := by
  refine (Reader.dense_cuts F).mono ?_
  rintro _ ⟨y, rfl⟩
  intro Y i
  exact Bundle.rational_range (y Y i).X (F Y) (y Y i).f

lemma prices_of_dense [R.IsDense] [RangeAPI] (fee : Point R → Inputs F V → (J → Bool) → ℝ)
    (ct : ∀ c, Continuous fun p : Point R × Inputs F V => fee p.1 p.2 c)
    (eqn : ∀ (P : PointFunctor R) y, Rational F y → ∀ c, fee P.point y c = pointPrice F t P y c) :
    Prices F t fee := by
  refine ⟨ct, eqn, fun y c => ?_, dense_rational F⟩
  refine closure_minimal (t := {z | fee (Point.generic R) z c = genericPrice F t z c}) ?_
    (isClosed_eq ((ct c).comp (continuous_const.prodMk continuous_id))
      (continuous_genericPrice F t c)) (dense_rational F y)
  exact fun z hz => (eqn (PointFunctor.generic R) z hz c).trans (pointPrice_generic F t hz c)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
