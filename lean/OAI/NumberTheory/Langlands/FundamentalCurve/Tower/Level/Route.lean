module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trek
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictPost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Routing trails (translation, level increase)
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

public section

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X Y Z V : L.H.Bundle} {p q : L.CompactPt → ℝ}

variable {M : T.Level}

/-- Compatibility of a functor with trails and budgets.
Spent transverse amount scales by the same factor as depths. -/
structure Routing (L M : T.Level) (f : AddMap L.H M.H)
    (π : M.CompactPt → L.CompactPt) (s : ℝ) : Prop where
  pos : 0 < s
  rank (X : L.H.Bundle) : (f.bundle X).rank = X.rank
  transverse (X : L.H.C) [IsTorsion X] : M.transverse (f.c X) = s * L.transverse X
  wandering (x : M.Pt) : ¬ IsCompact (MulAction.orbit M.Z x) →
    (∀ X, x (f.c X) = L.H.rk X) ∨
    ∃ y : L.Pt, ¬ IsCompact (MulAction.orbit L.Z y) ∧ ∀ X, x (f.c X) = y X
  depth (x : M.CompactPt) {X Y : L.H.Bundle} {g} : X.Rat Y g →
    x.depth (f.bundle X) (f.bundle Y) (f.g.map g) = ↑s * (π x).depth X Y g

variable {f : AddMap L.H M.H} {π : M.CompactPt → L.CompactPt} {s : ℝ}

lemma Trail.map (r : L.Routing M f π s) {g} (h : L.Trail X Y p g) :
    M.Trail (f.bundle X) (f.bundle Y) (s • (p ∘ π)) (f.g.map g) where
  rat := f.rat h.rat
  wandering x hx := by
    rcases r.wandering x hx with e | ⟨y,hy,e⟩
    · exact (f.strictAt_iff _ (Point.generic L.H) x.toPoint.read e h.rat).mpr
        (strictAt_generic_pt h.rat Point.isGeneric_generic)
    · exact (f.strictAt_iff _ y.toPoint x.toPoint.read e h.rat).mpr (h.wandering y hy)
  compact x := by
    rw [r.depth x h.rat,Pi.smul_apply,smul_eq_mul,EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h.compact _) (by exact_mod_cast r.pos.le)

lemma Trek.map (r : L.Routing M f π s) {b g} (h : L.Trek X Y p q b g) :
    M.Trek (f.bundle X) (f.bundle Y) (s • (p ∘ π)) (s • (q ∘ π)) (s * b) (f.g.iso g) := by
  refine ⟨h.hom.map r,h.inv.map r,?_⟩
  change M.transverse.debit (f.bundle X) (f.bundle Y) (f.g.map g.hom) +
    M.transverse.debit (f.bundle Y) (f.bundle X) (f.g.map g.inv) ≤ _
  rw [r.rank,f.debit_eq r.transverse h.hom.rat,f.debit_eq r.transverse h.inv.rat,
    ← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.debit r.pos.le

lemma Move.map (r : L.Routing M f π s) {b} (h : L.Move X Y p q b) :
    M.Move (f.bundle X) (f.bundle Y) (s • (p ∘ π)) (s • (q ∘ π)) (s * b) := by
  obtain ⟨hx,g,hg⟩ := h
  refine ⟨(r.rank X).symm ▸ hx,f.g.iso g,?_⟩
  rw [← smul_sub,← smul_neg,← smul_sub]
  exact hg.map r

lemma Trail.map_one (r : L.Routing M f π 1) {g} (h : L.Trail X Y p g) :
    M.Trail (f.bundle X) (f.bundle Y) (p ∘ π) (f.g.map g) := by
  simpa only [one_smul] using h.map r

lemma Trek.map_one (r : L.Routing M f π 1) {b g} (h : L.Trek X Y p q b g) :
    M.Trek (f.bundle X) (f.bundle Y) (p ∘ π) (q ∘ π) b (f.g.iso g) := by
  simpa only [one_smul,one_mul] using h.map r

lemma Move.map_one (r : L.Routing M f π 1) {b} (h : L.Move X Y p q b) :
    M.Move (f.bundle X) (f.bundle Y) (p ∘ π) (q ∘ π) b := by
  simpa only [one_smul,one_mul] using h.map r

theorem routing_translate (L : T.Level) [L.WindowDepth] [T.FeeLift] (h : L.D.ActsPoint)
    (z : L.Z) :
    L.Routing L (L.D.translate false z).toAddMap (z • ·) z.scale where
  pos := z.scale_pos
  rank X := by
    have eq := h z (Point.generic L.H) X.obj
    rw [L.D.actPoint_generic] at eq
    rw [Bundle.rank_eq_rk,Bundle.rank_eq_rk]
    exact eq.symm
  transverse X _ := FeeLift.tr L z X
  wandering x hx := Or.inr ⟨z • x, by rwa [MulAction.orbit_smul], fun X =>
    (h.smul_apply z x X).symm⟩
  depth x _ _ _ hg := x.depth_translate z hg

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
