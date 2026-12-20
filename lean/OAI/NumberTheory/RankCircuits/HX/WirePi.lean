/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Codiag

/-!
# kx.Wire maps into products
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}} {W Z : I → kx.Wire}

namespace Pin

@[simp] theorem eval_act_tuple [G.Small I] {f : ∀ i, kx.Arr A (W i)} {x : C.Pin s A} {i : I}
    (hW : Legal W := by legal) (hf : Legal f := by legal) :
    (C.act (Knobs.tuple f) x).eval i = C.act (f i) x := by
  rw [eval, ← act_comp, Knobs.Coherent.eval_tuple hW hf]

@[simp] theorem eval_act_block [G.Small I] {f : ∀ i, kx.Arr (W i) (Z i)}
    {x : C.Pin s (Knobs.pi W)} {i : I}
    (hW : Legal W := by legal) (hZ : Legal Z := by legal) (hf : Legal f := by legal) :
    (C.act (Knobs.block f) x).eval i = C.act (f i) (x.eval i) := by
  rw [Knobs.block, eval_act_tuple hZ (by legal), act_comp, act_eval]


@[simp] theorem eval_act_single_self [G.Small I] {i : I} {x : C.Pin s (W i)} (hW : Legal W := by legal) :
    (C.act (Knobs.single W i) x).eval i = x := by
  rw [eval, ← act_comp, Knobs.Coherent.eval_single_self hW, act_id]

@[simp] theorem eval_act_single_of_ne [G.Small I] {i j : I} {x : C.Pin s (W i)}
    (h : j ≠ i) (hW : Legal W := by legal) :
    (C.act (Knobs.single W i) x).eval j = 0 := by
  rw [eval, ← act_comp, Knobs.Coherent.eval_single_of_ne h hW, act_zero_map]

variable [s.q.Small I]

theorem act_sum {f : kx.Arr A B} {x : I → C.Pin s A}
    (hx : Legal x := by legal) :
    C.act f (∑ₚ i, x i) = ∑ₚ i, C.act f (x i) := by
  have := s.small I
  unfold sum
  rw [← act_comp, Knobs.Coherent.comp_codiag, act_comp]
  exact congrArg _ (pi_ext (by simp (disch := licit)))

@[simp] theorem fst_sum {x : I → C.Pin s (Knobs.prod A B)} (hx : Legal x := by legal) :
    (∑ₚ i, x i).fst = ∑ₚ i, (x i).fst :=
  act_sum (f := Knobs.fst ..) hx

@[simp] theorem snd_sum {x : I → C.Pin s (Knobs.prod A B)} (hx : Legal x := by legal) :
    (∑ₚ i, x i).snd = ∑ₚ i, (x i).snd :=
  act_sum (f := Knobs.snd ..) hx

end Pin
end OAI.NumberTheory.RankCircuits.HX
