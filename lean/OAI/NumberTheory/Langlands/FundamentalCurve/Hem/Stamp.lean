module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.WatchTerm

/-! Point prices on arbitrary cuts: literal computation with continuous specialization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Topology

variable {R : Arith}

/-- Specialization on arbitrary cuts by continuity. -/
structure Stamp (P : PointFunctor R) where
  sp (A : R.Bundle) : A.Cut → Sb (P.F A.obj)
  rational (A : R.Bundle) {u : A.Cut} (h : A.Rational u) : sp A u = P.sp A u
  continuous (A) : Continuous (sp A)

theorem stamp_exists [R.IsDense] (P : PointFunctor R) [LengthComplete P.D] :
    Nonempty (Stamp P) := by
  let g := fun A : R.Bundle => fun y : {y // A.Rational y} => P.sp A y
  have c A : LipschitzWith 1 (g A) := .mk_one fun y z =>
    (P.dist_sp y.prop z.prop).trans_le (P.point.spDist_le ..)
  exact ⟨⟨fun A => (IsDense.dense A).extend (g A),
    fun A _ h => (IsDense.dense A).extend_eq (c A).continuous ⟨_, h⟩,
    fun A => ((IsDense.dense A).uniformContinuous_extend (c A).uniformContinuous).continuous⟩⟩

variable {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}
  (F : AF C R.B) (t : PPTrial V J X)
  {P : PointFunctor R} (s : Stamp P)

def Stamp.price (y : Inputs F V) (c : J → Bool) : ℝ :=
  let G := F.seq (R.obj.seq P.F.toAF)
  G.rankPP.len <| t.read (S := G.pp.toRawPP)
    (fun {Y} i => s.sp (F Y) (y Y i))
    (fun j => if c j then ⊤ else ⊥)

theorem Stamp.continuous_price (c) : Continuous fun y => s.price F t y c := by
  rw [continuous_iff_continuousAt]; intro y
  let S := (F.seq (R.obj.seq P.F.toAF)).rankPP
  let x : Inputs F V → ∀ {Y}, (V Y ⊕ J) → S.pred Y := fun z {Y} =>
    Sum.elim (fun i => s.sp (F Y) (z Y i)) (fun j => if c j then ⊤ else ⊥)
  refine (continuous_rk.tendsto _).comp
    (Watch.tendsto_eval t (l := 𝓝 y) (x := x) (y := x y) ?_)
  rintro Y (i | j)
  · exact ((s.continuous _).comp ((continuous_apply i).comp (continuous_apply Y))).tendsto _
  · exact tendsto_const_nhds

variable {F t}

theorem Prices.stamp {fee} (p : Prices F t fee) (s : Stamp P) (y c) :
    fee P.point y c = s.price F t y c := by
  refine closure_minimal ?_ (isClosed_eq
    ((p.continuous c).comp (continuous_const.prodMk continuous_id))
    (s.continuous_price F t c)) (p.dense y)
  intro z hz
  have e {Y} (i : V Y) := s.rational (F Y) (hz Y i)
  refine (p.rational P z hz c).trans ?_
  simp_rw [pointPrice, Stamp.price, e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
