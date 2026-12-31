module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Proceeds

/-!
# Vessel: amplified post rule with recovery and endpoint bounds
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

namespace Season
variable {c : V.Coil J δ n}
variable (s : Season c m X F R ε μ H q)
variable (b : V.Stamp q (1+H/n))

abbrev Vessel (T : Rule m E) :=
  D.Ride (c.bank m b) (c.long H) (c.step ε) (c.p m) s.coupons (T.extend (c.port m))

include s in
lemma amp_len :
    len N (D.L.batch (c.bank m b) (c.step ε)).code = M.crop J.pos ε :=
  (s.reapR b).2.2.2

lemma vessel (ht : D.Formula T) : Nonempty (s.Vessel b T) := ride (ht.extend _) ..

variable [SurfaceTheorem]

include s in
lemma balance_le (ht : D.Formula T) : c.balance b X F T ≤ len N E := by
  rw [← s.proceedsR b ht]
  refine (s.legalR.weigh_mono (scroll_formula (ht.extend (c.port m)) (c.bank m b) (c.long H))
    (D.formula_hold _ (c.bank m b) E) (fun _ _ => inf_le_left)).trans ?_
  rw [s.legalR.mass_hold,s.fareR,one_mul]

lemma upper (ht : D.Formula T) (v : s.Vessel b T) :
    D.mass v.ride (s.after R) ≤ (D.mass T X + 2*μ*len N E) * M.crop J.pos ε := by
  refine (v.upper s.leftC (s.slick b)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (s.proceedsL b ht)
    (s.leftC.rate_nn s.coupons)) le_rfl).trans ?_
  rw [mul_assoc,s.rateL]
  exact le_of_eq (by ring)

lemma lower (ht : D.Formula T) (v : s.Vessel b T) :
    (c.balance b X F T - 3*μ*len N E) * M.crop J.pos ε ≤ D.mass v.ride (s.after (1-ε)) := by
  refine le_trans ?_ (v.lower s.rightC (s.reapR b).1)
  rw [s.fareR b,one_mul,s.proceedsR b ht]
  refine le_trans ?_ (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_right (s.reapR b).2.1 ((len N).nonneg _))
    (mul_le_mul_of_nonneg_left s.rateR (sub_nonneg.mpr (s.balance_le b ht)))) le_rfl)
  have h := mul_nonneg (mul_nonneg s.fine.le (s.balance_nn b ht))
    (show 0 ≤ M.crop J.pos ε from Real.rpow_nonneg s.ep.le _)
  linarith only [h]

lemma overlap (ht : D.Formula T) (v : s.Vessel b T) (hu : D.Formula U) :
    (D.mass U (ModeShift X F (δ/(1-ε))) -
        (1+μ) * (D.short U T X * ceilingFee J H) - 2*μ*len N E) * M.crop J.pos ε ≤
      D.mass (v.ride ⊓ (U.extend (c.starboard m)).amplify ⊤) (s.after (1-ε)) := by
  change _ ≤ D.mass (v.ride ⊓ ((U.extend (c.port m)).fat (c.p m)).amplify ⊤) _
  have hy := (v.overlap s.rightC (s.reapR b).1 (s.reapR b).2.2.1 (hu.extend (c.port m)))
  refine le_trans ?_ hy
  rw [s.legalR.short_extend port_free hu ht,
    show (s.before (1-ε)).submatrix (c.port m).a (c.port m).a = X by rfl]
  have g := s.legal.short_nn hu ht
  refine le_trans ?_ (sub_le_sub (sub_le_sub (s.proceeds_post b hu) (mul_le_mul
    (mul_le_mul_of_nonneg_left (s.pay_long b) g) s.rateR
    (s.rightC.rate_nn _) (mul_nonneg g (Real.exp_pos _).le))) le_rfl)
  exact le_of_eq (by ring)

end Season

lemma Season.pivot [SurfaceTheorem] {c : V.Coil J δ n}
    (s : Season c m X F (1-ε) ε μ H q) (b : V.Stamp q (1+H/n))
    (ht : D.Formula T) :
    D.mass T (ModeShift X F (δ/(1-ε))) ≤ c.balance b X F T + 3*μ*len N E := by
  obtain ⟨v⟩ := s.vessel b ht
  have a := s.rateL
  rw [sub_add_cancel,ModeAlg.crop,Real.one_rpow,one_mul] at a
  have u := v.upper s.leftC (s.slick b)
  erw [a,s.proceedsR b ht] at u
  have h := ((s.overlap b ht v ht).trans
    (s.rightC.post.weigh_mono (Rule.Template.inf v.formula
      (Rule.Template.amplify (ht.extend _) _)) v.formula inf_le_left)).trans u
  rw [short,inf_idem,sub_self,zero_mul,mul_zero] at h
  apply (mul_le_mul_iff_left₀ (show 0 < M.crop J.pos ε from Real.rpow_pos_of_pos s.ep _)).mp
  linarith only [h]

end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
