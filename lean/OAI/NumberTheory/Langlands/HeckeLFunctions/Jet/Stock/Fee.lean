module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock.Expose
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Graph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cost of moving an exposure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}
  {s : Stock P H} {s' : Stock P' H}

def image (s : Stock P H) (A : R.Bundle) (e : Mor A.gen (P.bundle X).gen) :=
  s.enter (s.expose A e).range

namespace Law

variable [R.Coherent] (l : s.Law m)
    {A B : R.Bundle} {e : Mor A.gen (P.bundle X).gen} {g : Mor B.gen (P.bundle Y).gen}

include l

theorem rank (re : A.Rat (P.bundle X) e) (he : e.Monic) :
    rk (s.image A e) = R.capacity 0 A.obj - R.capacity (-m) A.obj := by
  have h := s.len.ker_add_rk (s.expose A e)
  rw [l.toLaw.eval_ker re he (l.eval re), l.ker re he, l.mid, Length.rk, l.weight,
    ← ENNReal.ofReal_add (R.capacity_nonneg ..) (S.sys.rk_nonneg _)] at h
  apply eq_sub_of_add_eq'
  exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg (R.capacity_nonneg ..) (S.sys.rk_nonneg _))
    (R.capacity_nonneg ..)).mp h

omit l in
private theorem fee_cap {f} (r : A.Rat B f) :
    R.capacity 0 A.obj ≤ R.capacity 0 (A.domain B f).obj + (A.form.pole B.form f).toReal := by
  have p : (A.form.pole B.form f : EReal) = ↑(R.deg (A.domain B f).quot) := by
    rw [Form.coe_pole, Bundle.deg_form, Bundle.bip_form, Bundle.d_form, r.d_graph,
      ← EReal.coe_sub]
    unfold Bundle.deg
    rw [R.deg_exact (A.domain B f).short]
    simp
  apply (R.capacity_short 0 (A.domain B f).short).trans
  have := (A.fiber_eq_top _).mp r.fiber_domain
  rw [R.capacity_torsion _ (A.domain B f).quot]
  have eq := congrArg EReal.toReal p
  simp at eq
  exact le_of_eq (by rw [eq])

variable {L : S.sys.Loader S.sys H} (ld : s.Loaded L)

include ld
theorem fee (re : A.Rat (P.bundle X) e) (he : e.Monic) (rg : B.Rat (P.bundle Y) g)
    {f} (r : A.Rat B f) {v : S.A X Y} (rv : (P.bundle X).Rat (P.bundle Y) (P.arr v))
    (sq : e ≫ₐ P.arr v = f ≫ₐ g) :
    gap (s.image A e) (S.pull (L.arr v) (s.image B g)) ≤ (A.form.pole B.form f).toReal := by
  let d := A.domain B f
  let D := Bundle.of d.obj
  let i := D.map A d.incl
  have rr := (D.rat_map A d.incl).seq re
  have roof : i ≫ₐ f = D.map B r.eval := by
    unfold i Bundle.map; rw [Mor.seq_assoc]
    exact congrArg (D.iso.inv ≫ₐ ·) r.roof_eval
  have pi : P.arr (aid (S.i X)) = aid _ := P.shift.arr_aid X
  have lo : s.image D (i ≫ₐ e) ≤ s.image A e := by
    have h := link_image l ld rr re (f := aid _) (by rw [pi]; apply Bundle.rat_aid)
      d.incl (by rw [pi, Mor.seq_aid])
    erw [L.arr_aid, Scope.pull, Mor.aid_pull] at h
    exact h
  have hi : s.image D (i ≫ₐ e) ≤ S.pull (L.arr v) (s.image B g) :=
    link_image l ld rr rg rv r.eval (by rw [Mor.seq_assoc, sq, ← Mor.seq_assoc, roof])
  apply (sub_le_sub_left (rk_mono (le_inf lo hi)) _).trans
  rw [l.rank re he, l.rank rr (((D.monic_map_iff ..).mpr d.incl_monic).seq he)]
  change _ - (R.capacity 0 d.obj - R.capacity (-m) d.obj) ≤ _
  linarith [R.capacity_monic (-m) d.incl_monic, fee_cap r]

end Law

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock
