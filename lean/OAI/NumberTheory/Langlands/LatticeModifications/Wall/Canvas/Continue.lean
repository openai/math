module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FullToneAPI

/-!
Extension on inject-continuous maps into complete spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory DG Lab MeasureTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]

namespace Canvas

variable (C : Canvas D)
  {f : MarkCH D.wtRep w →ₗ[ℂ] M} (hf : Regular f)

private def data (hf : Regular f) {a}
    (x : Op (bounded R.p R.k R.σ w a).toPt) : D.plaques.weights →L[ℂ] M :=
  ⟨f ∘ₗ MarkCH.inject D.wtRep x, hf x⟩

section Complete
variable [CompleteSpace M]

private def term (hf : Regular f) {a} (x : Op (bounded R.p R.k R.σ w a).toPt) :=
  (data hf x).extend C.inc

omit [ChowPointAPI R.k] [ProperCancel (Space R.k)] in
private lemma term_inc {a} (x : Op (bounded R.p R.k R.σ w a).toPt) (u) :
    term C hf x (C.inc u) = f (MarkCH.inject D.wtRep x u) :=
  (data hf x).extend_eq C.dense C.iso.isUniformInducing _

private def family (hf : Regular f) : MarkCH.Family C.rep w M where
  app a :=
    { toFun := fun x => (term C hf x).toLinearMap
      map_zero' := by
        ext u
        change term C hf 0 u = 0
        induction u using C.dense.induction_on with
        | hp => exact isClosed_eq (term C hf _).continuous continuous_const
        | ih => rw [term_inc, map_zero, LinearMap.zero_apply, map_zero]
      map_add' := by
        intro x y
        ext u
        change term C hf (x+y) u = term C hf x u + term C hf y u
        induction u using C.dense.induction_on with
        | hp =>
          exact isClosed_eq (term C hf _).continuous
            ((term C hf x).continuous.add (term C hf y).continuous)
        | ih => rw [term_inc, term_inc, term_inc, map_add, LinearMap.add_apply, map_add] }
  expand h x := by
    ext u
    change term C hf (x.post _ _) u = term C hf x u
    induction u using C.dense.induction_on with
    | hp => exact isClosed_eq (term C hf _).continuous (term C hf x).continuous
    | ih => rw [term_inc, term_inc, MarkCH.inject_expand]
  translate {a b j} h x u := by
    change term C hf (x.post _ _) (C.rep j u) = term C hf x u
    induction u using C.dense.induction_on with
    | hp =>
      exact isClosed_eq ((term C hf _).continuous.comp (C.use j).continuous)
        (term C hf x).continuous
    | ih => rw [rep_inc, term_inc, term_inc, MarkCH.inject_translate]

lemma continues (hf : Regular f) : C.Continues f (C.further f) := by
  apply Classical.epsilon_spec
  refine ⟨(family C hf).lift, ?_, ?_⟩
  · intro a x
    simp only [MarkCH.Family.lift_inject]
    exact (term C hf x).continuous
  · intro a x u
    rw [MarkCH.Family.lift_inject]
    exact term_inc C hf x u

end Complete

variable {C} {g g' : MarkCH C.rep w →ₗ[ℂ] M} {f' : MarkCH D.wtRep w →ₗ[ℂ] M}

lemma Continues.unique (h : C.Continues f g) (h' : C.Continues f g') : g = g' := by
  apply MarkCH.inject_ext
  intro a x u
  induction u using C.dense.induction_on with
  | hp => exact isClosed_eq (h.continuous x) (h'.continuous x)
  | ih => rw [h.inject, h'.inject]

omit [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma Continues.add (h : C.Continues f g) (h' : C.Continues f' g') :
    C.Continues (f + f') (g + g') where
  continuous x := (h.continuous x).add (h'.continuous x)
  inject x u := by rw [LinearMap.add_apply, LinearMap.add_apply, h.inject, h'.inject]

lemma Continues.sub (h : C.Continues f g) (h' : C.Continues f' g') :
    C.Continues (f - f') (g - g') where
  continuous x := (h.continuous x).sub (h'.continuous x)
  inject x u := by rw [LinearMap.sub_apply, LinearMap.sub_apply, h.inject, h'.inject]

lemma Continues.smul (h : C.Continues f g) (r : ℂ) :
    C.Continues (r • f) (r • g) where
  continuous x := continuous_const.smul (h.continuous x)
  inject x u := by rw [LinearMap.smul_apply, LinearMap.smul_apply, h.inject]

lemma Continues.regular (h : C.Continues f g) : Regular f := by
  intro a x
  simp_rw [← h.inject]
  exact (h.continuous x).comp C.inc.continuous

lemma Regular.continues_smooth (h : Regular f) : (smooth D).Continues f f where
  continuous x := h x
  inject _ _ := rfl

end Canvas


end OAI.NumberTheory.Langlands.LatticeModifications.Wall
