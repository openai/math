module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxKit.Tax
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Specialization and links
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith}
variable {A B : Reg R} {v : R.Place} {T : ℝ} [v.canSpec.Good]

lemma Link.sp_push (e : Link A B) (X : A.Cut) :
    sp v T B.b (e.iso.hom.push X) =
      ((v.reduce (-T) 0).map e.fits.lift.hom).push (sp v T A.b X) := by
  unfold sp
  apply le_antisymm
  · have h := v.canSpec.push_sp_le (-T) 0 B.b A.b (X := e.iso.hom.push X)
      (Y := X) e.fits.lift.inv (by rw [Bundle.Fits.map_lift_inv,
        ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push])
    have g := ((v.reduce (-T) 0).map e.fits.lift.hom).push_mono h
    rwa [← Mor.seq_push, ← AF.map_seq, IsoA.inv_hom, AF.map_aid,
      Mor.aid_push] at g
  · exact v.canSpec.push_sp_le _ _ _ _ _ (by rw [Bundle.Fits.map_lift_hom])

lemma ExactJoin.link (e : Link A B) {X Y : A.Cut} (h : ExactJoin v T A.b X Y) :
    ExactJoin v T B.b (e.iso.hom.push X) (e.iso.hom.push Y) := by
  unfold ExactJoin
  rw [← Mor.push_sup, e.sp_push, e.sp_push, e.sp_push, h, Mor.push_sup]

lemma Joint.mv [Coherent R] (e : Link A B) {F G : BS A}
    (h : Joint v T A.b F.s G.s) :
    Joint v T B.b (F.mv e).s (G.mv e).s :=
  fun t u => (h t u).link e
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
