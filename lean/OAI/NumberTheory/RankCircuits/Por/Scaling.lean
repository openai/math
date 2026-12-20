/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import OAI.NumberTheory.RankCircuits.NSA.StdPart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA


open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (A B : X.Flag)
  {ε k : ℝˢ} {d : ℝ}


private lemma res {x : ℝˢ} (m : G.Mod x) : HasSt (G.res x) d ↔ HasSt x d := by rtrop

private lemma mul_val (x : G.R) (m : G.Mod k) :
    HasSt (G.res k * x) d ↔ HasSt (x.val * k) d := by
  rw [← res (G := G) (by trop),Scale.res_mul x.mod m,Scale.res_val,mul_comm]

variable (p : 0 < ε) (m : G.Mod ε⁻¹)
include p

lemma sq_scale :
    HasSt ((A.scale ε⁻¹ m).nd (B.scale ε⁻¹ m) ^ 2) d ↔
      HasSt ((A.nd B ^ 2).val/ε^2) d := by
  rw [Flag.nd,Flag.unitPt_scale,Flag.unitPt_scale,Pt.d_smul,
      max_eq_left (by rtrop),mul_pow,← Scale.res_pow m,div_eq_mul_inv,← inv_pow]
  exact mul_val _ (by trop)

lemma tail_scale (k' : G.Mod (k*ε)) :
    HasSt ((A.scale ε⁻¹ m).ntail (B.scale ε⁻¹ m) (G.res k)) d ↔
      HasSt ((A.ntail B (G.res (k*ε))).val/ε) d := by
  have e : G.res k = G.res ε⁻¹ * G.res (k*ε) := by
    rw [← Scale.res_mul m k',mul_comm k,inv_mul_cancel_left₀ p.ne']
  rw [Flag.ntail,Flag.unitPt_scale,Flag.unitPt_scale,e,Pt.tail_smul _ _ _ (by rtrop),
      div_eq_mul_inv]
  exact mul_val _ m
