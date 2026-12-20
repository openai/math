module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
## Split injections and bar actions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
namespace WC.Bundle
open OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B : W.Bundle}

theorem bar_id (A : W.Bundle) (v d) :
    (A.spec_id v).bar d = (A.bar v d).id := by
  apply Obj.Hom.ext
  intro z
  obtain ⟨x,rfl⟩ := (A.base v).cls_surj _ z
  rw [Spec.bar, Tower.Hom.win_cls]
  rfl

variable {f : A.obj ⟶ₒ B.obj} {f' : B.obj ⟶ₒ A.obj} {v : V}
  {g : A.loc v ⟶ₜ B.loc v} {g' : B.loc v ⟶ₜ A.loc v}

namespace Spec

theorem bar_leftInverse (h : A.Spec B f v g) (h' : B.Spec A f' v g')
    (l : Function.LeftInverse f' f) (d) :
    Function.LeftInverse (h'.bar d) (h.bar d) := by
  intro z
  obtain ⟨x,rfl⟩ := (A.base v).cls_surj _ z
  rw [bar, bar, Tower.Hom.win_cls, Tower.Hom.win_cls]
  exact congrArg _ (Subtype.ext (h.sync.leftInverse h'.sync l x))

theorem bar_map_eq (h : A.Spec B f v g) (h' : B.Spec A f' v g')
    (l : Function.LeftInverse f' f) {d} (hd : 0 ≤ d) (X) :
    (h.bar d).map (A.trace v d X) = B.trace v d (f.map X) := by
  apply eq_of_len_eq (h.bar_map_le d le_rfl)
  rw [Obj.Hom.len_map_of_injective (h.bar_leftInverse h' l d).injective,
    A.len_trace _ hd, B.len_trace _ hd, Obj.Hom.len_map_of_injective l.injective]

theorem dist_trace_map (h : A.Spec B f v g) (h' : B.Spec A f' v g')
    (l : Function.LeftInverse f' f) {d} (hd : 0 ≤ d) (X Y) :
    dist (B.trace v d (f.map X)) (B.trace v d (f.map Y)) =
      dist (A.trace v d X) (A.trace v d Y) := by
  have hi := (h.bar_leftInverse h' l d).injective
  rw [← h.bar_map_eq h' l hd, ← h.bar_map_eq h' l hd,
    dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, Obj.Hom.gap_map_eq hi, Obj.Hom.gap_map_eq hi]

end Spec

theorem Integral.dist_trace_map (h : A.Integral B f) (h' : B.Integral A f')
    (l : Function.LeftInverse f' f) (v) {d} (hd : 0 ≤ d) (X Y) :
    dist (B.trace v d (f.map X)) (B.trace v d (f.map Y)) =
      dist (A.trace v d X) (A.trace v d Y) :=
  (h.specialize v).dist_trace_map (h'.specialize v) l hd X Y

theorem grade_trace (A : W.Bundle) (v) {d} (hd : 0 ≤ d) : Grade d (A.trace v d) :=
  ⟨hd, A.trace_top _ _, A.trace_mono _ _, fun X => (A.len_trace v hd X).trans (mul_comm ..)⟩

end WC.Bundle
end OAI.NumberTheory.ShaFiniteness
