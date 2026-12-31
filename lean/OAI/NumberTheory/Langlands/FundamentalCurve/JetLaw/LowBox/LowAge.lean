module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Age
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Depth inequalities on a high-to-low crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L} {t : Tape P L}
variable (ht : t.Valid) (e : LowBox L) {w : ℝ} {i : PIndex P}

include ht

/-- The crossed grade is confined to a prefix of the low slot.
Projecting to any sufficiently deep suffix factors the crossing through
the age-`x` slot. -/
theorem age_prefix (hp : i.2.1 ∈ t.uses) (w) {x q} (hx : x ≤ e.B.age)
    (hq : 0 < q) (h : q ≤ (x - e.h)*e.B.band.lower) :
    (e.arrow t w i).push (P.spDepth i.2.1 e.d (t.S e.B w) (t.ageGeneric e.B w x)) ≤
      (P.projDepth i.2.1 e.d q (t.S (e.C i.2.1) w).obj).ker := by
  let p := i.2.1
  have h' : e.h < x := sub_pos.mp
    (pos_of_mul_pos_left (hq.trans_le h) e.B.band.lower_pos.le)
  have hx' := e.pos.trans h'
  let D : Box L := ⟨e.B.band,min x e.B.age,lt_min hx' e.B.pos⟩
  have xd : D.age = x := min_eq_left hx
  have le : D ≤ e.B := ⟨le_rfl,min_le_right ..⟩
  have δ := (deltaPrime_pos p).le
  have c : Cross p (-1) D (e.C p) (depthLo p q) 0 := by
    refine ⟨(e.cross p).band,xd.symm ▸ h',neg_nonpos.mpr (mul_nonneg hq.le δ),?_⟩
    rw [depthLo, zero_sub, neg_neg, crossDepth, xd]
    exact (mul_le_mul_of_nonneg_right h δ).trans (e.lower p _).ge
  have sq : e.arrow t w i ≫ₐ P.projDepth p e.d q _ =
      P.projDepth p e.d q _ ≫ₐ
      t.resR p e.B D w (depthLo p q) 0 ≫ₐ t.cross p D (e.C p) w (depthLo p q) 0 :=
    ht.comparison_nat hp (ht.cross_comparison hp (e.cross p))
      ((ht.res_comparison _ _ _ le).seq (ht.cross_comparison hp c))
      (AF.id _) _ (fun f => (P.place p).slide_nat _ _ _ _ f) w
  have nat : t.resR p e.B D w (depthLo p e.d) 0 ≫ₐ P.projDepth p e.d q _ =
      P.projDepth p e.d q _ ≫ₐ t.resR p e.B D w (depthLo p q) 0 :=
    (P.place p).slide_nat ..
  unfold PrimePlaces.spDepth
  rw [ht.sp_ageGeneric hp, Tape.ageTail, dite_eq_left hx', Mor.push_le_iff,
    ← Mor.ker_seq, sq, ← Mor.seq_assoc, ← nat, Mor.seq_assoc]
  exact Mor.ker_le_seq ..

/-- Age-grade annihilation estimate used to bound colength.
This uses the upper depth bound of the period triangle argument. -/
theorem grade [HaveTapeRow] [LengthComplete R.G]
    (hp : i.2.1 ∈ t.uses) {x y q} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ e.B.age)
    (h : (e.h + (y - x))*e.B.band.upper ≤ q) (hq : q ≤ e.d) :
    P.spDepth i.2.1 e.d (t.S e.B w) (t.ageGeneric e.B w x) ⊓
        (P.projDepth i.2.1 e.d q (t.S e.B w).obj).ker ≤
      P.spDepth i.2.1 e.d (t.S e.B w) (t.ageGeneric e.B w y) ⊔
        (e.arrow t w i).ker := by
  have h0 : 0 ≤ q := (mul_nonneg
    (add_nonneg e.pos.le (sub_nonneg.mpr hxy)) e.B.band.upper_pos.le).trans h
  have δ := (deltaPrime_pos i.2.1).le
  unfold PrimePlaces.spDepth
  rw [ht.sp_ageGeneric hp, ht.sp_ageGeneric hp]
  apply ht.grade_cross hp (e.cross i.2.1) (by decide) w hx hxy hy
  · exact neg_le_neg (mul_le_mul_of_nonneg_right hq δ)
  · exact neg_nonpos.mpr (mul_nonneg h0 δ)
  · rw [e.upper, depthLo, zero_sub, neg_neg, add_sub_assoc]
    exact mul_le_mul_of_nonneg_right h δ

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox
