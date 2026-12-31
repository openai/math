module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Season.Ratios

/-!
# Auxiliary joint and marginal harvests
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice
open Arc Filter Topology
variable {R ε μ : ℝ}

namespace Coil
variable (c : V.Coil J δ n) (m : Machine D.P) (b : V.Stamp q (1 + H/n))

abbrev bank : Loom D.P (c.fore m).A :=
  b.bank ((sndA m.A c.B).trans (fstA _ J))

abbrev step (z) := M.steps c.e z

abbrev long (H : ℝ) : c.B.pos → Portion M :=
  fun _ => .inr (0,1+H/n)

end Coil

namespace Season
variable {c : V.Coil J δ n}
variable (s : Season c m X F R ε μ H q)
variable (b : V.Stamp q (1+H/n))

lemma sheetL :
    D.L.sheetOver (c.bank m b) (s.before R) = M.bed c.e (R+ε) := by
  rw [Meter.sheetOver, b.queries, b.diag]
  exact M.single_pre ..

lemma sheetR :
    D.L.sheetOver (c.bank m b) (s.after (1-ε)) = M.bed c.e ε := by
  rw [Meter.sheetOver, b.queries, b.diag]
  exact M.single_post ..

lemma joint :
    D.L.sheetOver ((c.bank m b).pair (c.p m)) (s.before R) = M.duplex c.e R ε s.t := by
  rw [Meter.sheetOver, D.L.queries_pair, D.L.diag_pair,
    b.queries,b.diag,D.spire_queries,
    D.meter.diag_spread (D.spire_spread _ _)]
  exact (M.joint_pre _ _ _ _ _ _ _ _ _ s.legalL.margin.hermitian).trans
    (M.inflate_target ..)

lemma slick :
    D.Slick (c.fore m) (s.before R) (c.bank m b) (c.p m) s.coupons (μ*M.crop J.pos ε) :=
  s.thresh _ _ _ (b.individual_bank _) s.leftC.sp (D.spire_bonus _ _)
    (s.joint b) (s.p_fare s.toYear.Rp)

include s in
lemma covers : D.L.Covers (c.bank m b) (1+H/n) :=
  b.covers _ (by have := s.toYear.Hp; positivity)

include s in
lemma pay_long :
    D.paylen (c.bank m b) (c.long H) ≤ ceilingFee J H :=
  (Meter.initial_len D.meter (s.covers b)).le.trans (c.bound s.toYear.Hp.le)

lemma reapL :
    D.Frugal (c.fore m) (s.before R) (c.bank m b) (c.step (R+ε)) (μ*M.crop J.pos (R+ε)) ∧
    M.crop J.pos (R+ε) - μ*M.crop J.pos (R+ε) ≤ D.L.fare (c.bank m b) (s.before R) ∧
    D.Factors (c.bank m b) (c.long H) (c.step (R+ε)) ∧
    D.paylen (c.bank m b) (c.step (R+ε)) = M.crop J.pos (R+ε) :=
  s.harvestL _ _ s.legalL (b.individual_bank _) (s.covers b) (s.sheetL b)

lemma reapR :
    D.Frugal (c.aft m) (s.after (1-ε)) (c.bank m b) (c.step ε) (μ*M.crop J.pos ε) ∧
    M.crop J.pos ε - μ*M.crop J.pos ε ≤ D.L.fare (c.bank m b) (s.after (1-ε)) ∧
    D.Factors (c.bank m b) (c.long H) (c.step ε) ∧
    D.paylen (c.bank m b) (c.step ε) = M.crop J.pos ε :=
  s.harvestR _ _ s.rightC.post (b.individual_bank _) (s.covers b) (s.sheetR b)

lemma fareR :
    D.L.fare (c.bank m b) (s.before (1-ε)) = 1 := by
  refine b.fare _ ?_
  exact congrArg (fun z => z.submatrix Sum.inr Sum.inr) s.right_base

end Season
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
