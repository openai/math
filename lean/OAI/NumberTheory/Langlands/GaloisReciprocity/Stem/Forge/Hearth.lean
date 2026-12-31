module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Forge
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.DegreeCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Forge

open ArithmeticIntersections Arith Mixed FundamentalCurve Winding _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Valuation

private theorem back_eq {E B : Base} [B.Valid]
    (r : Reversal E.R B.R) {T : Tower B}
    (A : T.Atlas) [A.Valid] (c : Backdrop T) {F : GField} (π : c.sky.G →ₜ* F.G)
    (h : ∀ x, π (c.q.proj x) = GalCompact.artin T.K F x) (w : ℝ) :
    back r (c.seat A) π w =
      ⟨r.symm.bundle (A.tape.T w),
        fun f => r.symm.cut ((A.label.post (GalCompact.artin T.K F)).kernel w f)⟩ := by
  have hl : (c.seat A).l.Valid := A.labelValid.post _ c.q.proj_surjective
  have e : (c.seat A).l.post π = A.label.post (GalCompact.artin T.K F) :=
    (A.label.post_post c.q.proj π).trans (congrArg _ (funext h))
  rw [← e]
  exact congrArg (EpochWire.mk _) (funext fun f =>
    congrArg _ (hl.kernel_post A.tapeValid π (epi h) w f).symm)

private theorem baseline {R : Arith} [Ambient R] : Cross.Baseline R := by
  intro X Y _ hy hr x
  have ht : Y.degree ⊤ = 0 := by
    change Y.d ⊤ = _
    rw [Y.d_top, hy.deg, EReal.coe_zero]
  change (X.tensor Y).degree _ = X.degree _
  rw [X.degree_left, Sb.rk_top, ht]
  change X.degree x * ↑Y.rank + _ = _
  simp [hr]

theorem blaze_of
    (warm : ∀ {B E : Base} [B.Valid] [E.Valid] {T : Tower B} [T.Valid]
      (A : T.Atlas) [A.Valid] {r : Reversal B.R E.R}, B.Dual E r →
      ∀ (F : GField) {w : ℝ}, 0 < w →
      GoodWire E F ⟨r.bundle (A.tape.T w),
        fun f => r.cut ((A.label.post (GalCompact.artin T.K F)).kernel w f)⟩ w) :
    Blaze := by
  intro E B _ _ r hd T _ _ A _ _ c F π h w hw
  rw [back_eq r A c π h]
  exact warm A hd.symm F hw

theorem strike [PeriodRings] [GenesisAPI] [Matchmaker]
    [HaveBase] [HaveTower] [HaveSC] [Base.HaveDual] [HaveSpindle] [HaveTiltTrick]
    (blaze : Blaze) (perform : Performer) :
    Bakery := by
  obtain ⟨B,_⟩ := HaveBase.valid
  obtain ⟨T,_⟩ := HaveTower.valid B
  obtain ⟨d,hd⟩ := exists_dualSpindle B
  exact bakery blaze perform (fun _ _ => baseline) T d hd

end OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Forge
