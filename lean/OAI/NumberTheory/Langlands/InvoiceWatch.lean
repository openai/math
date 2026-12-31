module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch.WatchArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# An invoice formula in terms of overlap

A two-arrow strict factorization, with no rank loss on either factor
at a rank reading. The codimension of the composite (if second
factor surjective generically) is exactly the overlap of range
and kernel. This follows by calculating in a watch.
-/

public section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands

lemma Length.invoice {C : Ac} [Abel C] (l : Length C ℝ)
    {X Y Z : C} (i : Mor X Y) (p : Mor Y Z) :
    l.rk p - l.rk (i ≫ₐ p) = l Y - l.sb (i.range ⊔ p.ker) := by
  have mod := l.modular i.range p.ker
  change _ = l.rk i + _ at mod
  linarith only [mod, l.rk_seq_add i p, l.ker_add_rk p]

namespace ArithmeticIntersections.Arith.Watch

variable {R : Arith} (w : Watch R) {A B C : R.Bundle}
  {f : Mor A.gen B.gen} {p : Mor B.gen C.gen}

lemma lenF (A : R.Bundle) :
    len w.D (w.F A.obj) = w.scale * len R.G A.gen :=
  (w.rank_bundle A.obj).trans (congrArg (w.scale * ·) A.rank_eq_rk.symm)

lemma sub_length {X : R.C} (S : Sb X) :
    (len w.D).sb (w.F.sub S) = len w.D (w.F X) - len w.D (w.F S.quot) := by
  rw [eq_sub_iff_add_eq, ← (len _).iso (w.rightExact.quotComp_isIso S).iso]
  exact (len _).sb_add_quot _

lemma sub_sat_length {X : A.Cut} (hx : A.Rational X) :
    (len w.D).sb (w.F.sub (A.sat X)) = w.scale * (len R.G).sb X := by
  have q : len w.D (w.F (A.sat X).quot) = w.scale * len R.G X.quot := w.lenF hx.quotBundle
  rw [w.sub_length, q, w.lenF, ← mul_sub, ← (len _).sb_add_quot X, add_sub_cancel_right]

omit w in
lemma range_rat (hf : A.Rat B f) : B.Rational f.range := by
  rw [← hf.fiber_im]; exact B.rational_fiber _

lemma sp_zero' (A B : R.Bundle) : w.sp A B 0 = 0 := by simpa using w.sp_map (A:=A) (B:=B) 0

lemma range_le_sat (hf : A.StrictAt B w.read f) :
    (w.sp A B f).range ≤ w.F.sub (B.sat f.range) := by
  rw [w.rightExact.sub_eq_ker_proj, Mor.range_le_ker_iff]
  let hr := range_rat hf.rat
  let q : Mor B.obj hr.quotBundle.obj := (B.sat f.range).proj
  change _ ≫ₐ w.F.map q = 0
  have hq := w.regular.strictAt (B.integral_map hr.quotBundle q)
  rw [← w.sp_map (A:=B) (B:=hr.quotBundle), ← w.sp_seq hf hq]
  suffices e : f ≫ₐ B.map hr.quotBundle q = 0 by rw [e, sp_zero']
  rw [show B.map hr.quotBundle q = f.range.proj from hr.quotBundle_map,
    ← Mor.range_le_ker_iff, Sb.ker_proj]

lemma sat_le_kernel (hf : A.StrictAt B w.read f) :
    w.F.sub (A.sat f.ker) ≤ (w.sp A B f).ker := by
  rw [AF.sub, Mor.range_le_ker_iff]
  let hr := hf.rat.ker
  let i : Mor hr.subbundle.obj A.obj := (A.sat f.ker).incl
  change w.F.map i ≫ₐ _ = 0
  have hi := w.regular.strictAt (hr.subbundle.integral_map A i)
  rw [← w.sp_map (A:=hr.subbundle) (B:=A), ← w.sp_seq hi hf]
  suffices e : hr.subbundle.map A i ≫ₐ f = 0 by rw [e, sp_zero']
  rw [show hr.subbundle.map A i = f.ker.incl from hr.subbundle_map,
    ← Mor.range_le_ker_iff, Sb.range_incl]

lemma range_sp_eq (hf : A.StrictAt B w.read f)
    (rk : A.obsRank B w.read f = w.scale * (len R.G).rk f) :
    (w.sp A B f).range = w.F.sub (B.sat f.range) := by
  apply (len_faithful _).sb_eq (w.range_le_sat hf)
  rw [w.sub_sat_length (range_rat hf.rat)]
  exact (w.rank_sp hf).trans rk

lemma ker_sp_eq (hf : A.StrictAt B w.read f)
    (rk : A.obsRank B w.read f = w.scale * (len R.G).rk f) :
    (w.sp A B f).ker = w.F.sub (A.sat f.ker) := by
  symm
  apply (len_faithful _).sb_eq (w.sat_le_kernel hf)
  rw [w.sub_sat_length hf.rat.ker]
  have a := (len _).ker_add_rk (w.sp A B f)
  rw [w.rank_sp hf, rk, w.lenF, ← (len _).ker_add_rk f, mul_add] at a
  exact (add_right_cancel a).symm

theorem invoice (hf : A.StrictAt B w.read f) (hp : B.StrictAt C w.read p)
    (rank_f : A.obsRank B w.read f = w.scale * (len R.G).rk f)
    (rank_p : B.obsRank C w.read p = w.scale * (len R.G).rk p) :
    B.obsRank C w.read p - A.obsRank C w.read (f ≫ₐ p) =
      w.read (B.sat f.range ⊔ B.sat p.ker).quot := by
  rw [← w.rank_sp hp, ← w.rank_sp (hf.seq w.regular hp), w.sp_seq hf hp,
      Length.invoice, w.range_sp_eq hf rank_f, w.ker_sp_eq hp rank_p,
      ← w.rightExact.sub_sup, w.sub_length, sub_sub_cancel]
  rfl
