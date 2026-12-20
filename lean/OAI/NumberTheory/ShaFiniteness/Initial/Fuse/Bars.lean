module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Neutral
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action

/-!
Basic facts about bars of specializing arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open Stage Stage.Obj Tower WC WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} {A B C : W.Bundle}
variable {v : V} {r : ℝ}

namespace Spec

variable {f f' : A.obj ⟶ₒ B.obj} {g g' : A.loc v ⟶ₜ B.loc v}
variable (p : A.Spec B f v g) (q : A.Spec B f' v g')

theorem bar_cls (r) (x) :
    p.bar r ((A.base v).cls _ x) =
      (B.base v).cls _ ⟨g x, p.sends x.2⟩ := Tower.Hom.win_cls ..

theorem bar_cls_eq_zero (r) (x) :
    p.bar r ((A.base v).cls _ x) = 0 ↔ g x ∈ (B.base v).down r := by
  rw [p.bar_cls, Lat.cls_eq_zero]

theorem bar_zero (h : g.Sends (A.base v) ((B.base v).down r)) :
    p.bar r = 0 := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ x
  exact (p.bar_cls_eq_zero ..).mpr (h x.2)

theorem bar_close (h : (g-g').Sends (A.base v) ((B.base v).down r)) :
    p.bar r = q.bar r := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ x
  rw [p.bar_cls, q.bar_cls, Lat.cls_eq_cls]
  exact h x.2

theorem bar_eq (e : f = f') (r) : p.bar r = q.bar r := by
  obtain rfl := e
  obtain rfl := p.unique q
  rfl

variable [W.Sound]

theorem bar_comp {h : B.obj ⟶ₒ C.obj} {k}
    (t : B.Spec C h v k) (p : A.Spec B f v g) (r) :
    (t.comp p).bar r = (t.bar r).comp (p.bar r) := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ x
  rw [bar_cls, Obj.Hom.comp_apply, bar_cls, bar_cls]
  rfl

end Spec

namespace Semistable
variable [W.Sound]
variable (ha : A.Semistable) (hb : B.Semistable)
variable {f : A.obj ⟶ₒ B.obj} (hf : A.Integral B f) {g : A.loc v ⟶ₜ B.loc v}
include ha hb hf

theorem trace_ker (p : A.Spec B f v g) (hr : 0 ≤ r) :
    A.trace v r f.ker = (p.bar r).ker := by
  unfold Obj.Hom.ker
  rw [ha.trace_comap hb hf p B.neutral_bot hr, trace_bot]

theorem trace_range (p : A.Spec B f v g) (hr : 0 ≤ r) :
    B.trace v r f.range = (p.bar r).range := by
  unfold Obj.Hom.range
  rw [ha.trace_map hb hf p ha.top hr, trace_top]

end Semistable
end OAI.NumberTheory.ShaFiniteness.WC.Bundle
