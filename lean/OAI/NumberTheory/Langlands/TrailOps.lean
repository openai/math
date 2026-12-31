module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.WatchBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Trail algebra
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

section
variable {R : Arith} [Spot R] {v : Place R} (e : v.Eval)
variable {A B U V : R.Bundle}

public lemma le_depth_through {s : Mor A.gen U.gen} {t : Mor V.gen B.gen}
    (hs : A.Integral U s) (ht : V.Integral B t) (f : Mor U.gen V.gen) :
    e.depth U V f ≤ e.depth A B (s ≫ₐ f ≫ₐ t) := by
  have ns := e.spot.strict_iff.mp (e.spot.strict_integral hs)
  have nt := e.spot.strict_iff.mp (e.spot.strict_integral ht)
  exact (le_add_of_nonneg_right nt).trans ((e.spot.depth_seq ..).trans
    ((le_add_of_nonneg_left ns).trans (e.spot.depth_seq ..)))

public lemma depth_square (i : IsoA A.obj U.obj) (j : IsoA B.obj V.obj)
    {f : Mor A.gen B.gen} {g : Mor U.gen V.gen}
    (h : f ≫ₐ B.map V j.hom = A.map U i.hom ≫ₐ g) :
    e.depth A B f = e.depth U V g := by
  have hi : f = A.map U i.hom ≫ₐ g ≫ₐ V.map B j.inv := by
    rw [← Mor.seq_assoc,← h,Mor.seq_assoc,← Bundle.map_seq,j.hom_inv,Bundle.map_aid,Mor.seq_aid]
  have hj : g = U.map A i.inv ≫ₐ f ≫ₐ B.map V j.hom := by
    rw [h,← Mor.seq_assoc,← Bundle.map_seq,i.inv_hom,Bundle.map_aid,Mor.aid_seq]
  apply le_antisymm
  · rw [hj]; exact e.le_depth_through (U.integral_map ..) (B.integral_map ..) f
  · rw [hi]; exact e.le_depth_through (A.integral_map ..) (V.integral_map ..) g

end

lemma map_tensor {R S : Arith} [Spot S] {v : Place S} (e : v.Eval)
    (m : TMap R S) (A B C D : R.Bundle) (f : Mor A.gen B.gen) (g : Mor C.gen D.gen) :
    e.depth (m.bundle (A.tensor C)) (m.bundle (B.tensor D)) (m.g.map (f ⊗ₐ g)) =
      e.depth ((m.bundle A).tensor (m.bundle C)) ((m.bundle B).tensor (m.bundle D))
        (m.g.map f ⊗ₐ m.g.map g) := by
  symm
  apply e.depth_square (m.tc.mul _ _) (m.tc.mul _ _)
  rw [m.mul_hom,m.mul_hom]
  exact m.tg.mul_nat f g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X Y Z V : L.H.Bundle} {p q : L.CompactPt → ℝ}

variable {f : Mor X.gen Y.gen}

lemma Trail.mono (h : L.Trail X Y p f) (hqp : q ≤ p) : L.Trail X Y q f :=
  ⟨h.rat,h.wandering,fun x => (EReal.coe_le_coe (hqp x)).trans (h.compact x)⟩

section
variable [Spot B.R]

lemma CompactPt.depth_seq_ge (x : L.CompactPt) (X Y Z : L.H.Bundle) (f g) :
    x.depth X Y f + x.depth Y Z g ≤ x.depth X Z (f ≫ₐ g) := by
  simp only [depth,AF.map_seq]
  exact x.eval.spot.depth_seq ..

lemma CompactPt.depth_tensor_eq (x : L.CompactPt)
    (hf : x.depth X Y f ≠ ⊥) {g} (hg : x.depth Z V g ≠ ⊥) :
    x.depth (X.tensor Z) (Y.tensor V) (f ⊗ₐ g) = x.depth X Y f + x.depth Z V g := by
  unfold depth
  exact (x.eval.map_tensor (L.horiz false).realize.toTMap ..).trans
    (x.eval.spot.depth_tensor hf hg)

lemma Trail.seq (h : L.Trail X Y p f) {g} (k : L.Trail Y Z q g) :
    L.Trail X Z (p + q) (f ≫ₐ g) where
  rat := h.rat.seq k.rat
  wandering x hx := (h.wandering x hx).seq x.toPoint.probe (k.wandering x hx)
  compact x := by
    rw [Pi.add_apply,EReal.coe_add]
    exact (add_le_add (h.compact x) (k.compact x)).trans (x.depth_seq_ge ..)

lemma Trail.tensor (h : L.Trail X Y p f) {g} (k : L.Trail Z V q g) :
    L.Trail (X.tensor Z) (Y.tensor V) (p + q) (f ⊗ₐ g) where
  rat := h.rat.tensor k.rat
  wandering x hx :=
    x.toPoint.spectator.strict_tensor x.toPoint.read (h.wandering x hx) (k.wandering x hx)
  compact x := by
    have nf := (lt_of_lt_of_le (EReal.bot_lt_coe _) (h.compact x)).ne'
    have ng := (lt_of_lt_of_le (EReal.bot_lt_coe _) (k.compact x)).ne'
    rw [Pi.add_apply,EReal.coe_add,x.depth_tensor_eq nf ng]
    exact add_le_add (h.compact x) (k.compact x)

end

lemma strictAt_generic_pt (h : X.Rat Y f) {x : Point L.H} (hx : x.IsGeneric) :
    X.StrictAt Y x f := by
  rw [Point.isGeneric_iff.mp hx]
  exact ⟨h,L.H.rk_eq_zero.mpr h.torsion_fee⟩

variable [L.WindowDepth]

lemma trail_zero : L.Trail X Y 0 f ↔ X.Strict Y f := by
  constructor
  · intro h
    refine ⟨h.rat, fun x => ?_⟩
    by_cases hg : x.IsGeneric
    · exact strictAt_generic_pt h.rat hg
    let y : L.Pt := ⟨x,hg⟩
    by_cases hc : IsCompact (MulAction.orbit L.Z y)
    · let z : L.CompactPt := ⟨y,hc⟩
      apply (z.strictAt_iff f).mpr
      simpa only [Pi.zero_apply,EReal.coe_zero] using h.compact z
    · exact h.wandering y hc
  · intro h
    refine ⟨h.rat, fun _ _ => h.strictAt _, fun x => ?_⟩
    rw [Pi.zero_apply,EReal.coe_zero]
    exact (x.strictAt_iff f).mp (h.strictAt _)

lemma Trail.strict (h : L.Trail X Y p f) (hp : 0 ≤ p) : X.Strict Y f :=
  trail_zero.mp (h.mono hp)

lemma trail_of_strict (h : X.Strict Y f) : L.Trail X Y 0 f :=
  trail_zero.mpr h

lemma trail_of_integral (h : X.Integral Y f) : L.Trail X Y 0 f :=
  trail_of_strict h.strict

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
