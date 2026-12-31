module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchParcel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Slopes from loss subquotient bounds
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {m a b : ℝ} {D : R.C}
variable {V U : R.Bundle}

/-- Subquotient bounds on the loss of an isogeny of rank m.
Test the loss object against arbitrary smaller parcel quotients. -/
@[expose] public def Toll (D : R.C) (m a b : ℝ) : Prop :=
  ∀ (E : Sb D) (W : R.Bundle), FromOn W E.quot →
    a * (m - W.rank) ≤ R.deg E.obj ∧ R.deg E.quot ≤ b * W.rank

private theorem widen {Z} {i : Mor Z V.obj} (hi : i.Monic) :
    ∃ S : Sb V.obj, i.range ≤ S ∧ R.rk S.obj = R.rk Z ∧ IsBundle S.quot := by
  have g := V.rational_fiber i.range
  refine ⟨V.sat _, g.le_sat_iff.mpr le_rfl, ?_, g.isSat.2⟩
  rw [← V.rank_fiber, g.fiber_sat,V.rank_fiber]
  exact R.rk_iso (i.range.incl_monic.iso hi i.range.range_incl)

variable [IsTorsion D]

private theorem shrink {q : Mor V.obj D} {Z} {i : Mor Z V.obj}
    (hi : i.Monic) (z : i ≫ₐ q = 0)
    {S : Sb V.obj} (le : i.range ≤ S) (rk : R.rk S.obj = R.rk Z) :
    R.deg Z + R.deg (S.incl ≫ₐ q).range.obj ≤ R.deg S.obj := by
  let f := S.incl ≫ₐ q
  obtain ⟨j,hj⟩ := S.incl_monic.exists_lift i (by simpa)
  obtain ⟨k,hk⟩ := f.ker.incl_monic.exists_lift j (by
    rw [Sb.range_incl,Mor.range_le_ker_iff]
    change _ ≫ₐ (S.incl ≫ₐ q) = _
    rw [← Mor.seq_assoc,hj,z])
  have km : k.Monic :=
    Mor.Monic.of_seq (g := f.ker.incl ≫ₐ S.incl) (by rwa [← Mor.seq_assoc,hk,hj])
  rw [R.deg_exact f.short_factor]
  exact add_le_add_left (R.deg_le_of_monic km (by
    rw [← rk,R.rk_exact f.short_factor,IsTorsion.rk_eq f.range.obj,add_zero])) _


private theorem net {q : Mor V.obj D} (hq : q.Epic) (n : V.Neutral)
    (t : Toll D V.rank a b) {Z} {i : Mor Z V.obj} (hi : i.Monic) (z : i ≫ₐ q = 0) :
    R.deg Z ≤ - R.deg D + b * (V.rank - R.rk Z) ∧
    R.deg Z ≤ -a * R.rk Z := by
  obtain ⟨S,le,rk,_⟩ := widen hi
  have neg : R.deg S.obj ≤ 0 :=
    EReal.coe_nonpos.mp ((V.deg_le_d_fiber _).trans (n.nonpos _))
  let E := (S.incl ≫ₐ q).range
  have sends : q.Sends S E := by
    rw [Mor.sends_iff_push,show E = q.push S by simp [E,Mor.range_seq]]
  have bill := t E (Bundle.of S.quot) ⟨sends.onQuot,Mor.Epic.of_seq (f := S.proj)
    (by rw [sends.proj_onQuot]; exact hq.seq E.proj_epic)⟩
  have slot : (Bundle.of S.quot).rank = V.rank - R.rk Z := by
    rw [V.rank_eq_rk,R.rk_exact S.short,rk,add_sub_cancel_left]
    rfl
  rw [slot,sub_sub_cancel] at bill
  have h : R.deg Z + R.deg E.obj ≤ 0 := (shrink hi z le rk).trans neg
  constructor
  · rw [R.deg_exact E.short]
    linarith [bill.2]
  · rw [neg_mul]
    linarith [bill.1]


public theorem Toll.slopes {q : Mor V.obj D} {j : Mor U.obj V.obj}
    (t : Toll D V.rank a b) (h : ShortExactA j q) (n : V.Neutral) :
    U.SlopesIn (-b) (-a) := by
  have bound (Z : Sb U.obj) := net h.epic n t (Z.incl_monic.seq h.monic)
    (by rw [Mor.seq_assoc,h.exact.seq_eq_zero,Mor.seq_zero])
  have de : U.deg = - R.deg D :=
    eq_neg_of_add_eq_zero_left ((R.deg_exact h).symm.trans n.deg)
  have ra : U.rank = V.rank := by
    rw [U.rank_eq_rk,V.rank_eq_rk,R.rk_exact h,IsTorsion.rk_eq D,add_zero]
  constructor
  · exact fun _ => U.d_le fun Z hz => EReal.coe_le_coe (by
      rw [← hz, U.rank_fiber,de,ra,neg_mul,sub_neg_eq_add]; exact (bound Z).1)
  · exact fun _ => U.d_le fun Z hz => EReal.coe_le_coe (by
      rw [← hz, U.rank_fiber]; exact (bound Z).2)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

