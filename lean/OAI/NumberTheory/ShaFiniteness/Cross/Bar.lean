module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Bar arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B C D : W.Bundle}

abbrev Integral.barArrow {f} (hf : A.Integral B f) (v d) :=
  (hf.specialize v).bar d

variable {v : V}

theorem Spec.bar_square {f f' g g' t t' u u'}
    (hf : A.Spec B f v t) (hg : B.Spec D g v u)
    (hf' : A.Spec C f' v t') (hg' : C.Spec D g' v u')
    (h : g.comp f = g'.comp f') (d) :
    (hg.bar d).comp (hf.bar d) = (hg'.bar d).comp (hf'.bar d) := by
  have k : u.comp t = u'.comp t' := (hg.comp hf).unique (by rw [h]; exact hg'.comp hf')
  refine Hom.ext fun z => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ z
  rw [Hom.comp_apply, Hom.comp_apply, bar, bar, bar, bar, Tower.Hom.win_cls, Tower.Hom.win_cls,
    Tower.Hom.win_cls, Tower.Hom.win_cls]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun k x.val))

theorem Integral.barArrow_square {f f' g g'}
    (hf : A.Integral B f) (hg : B.Integral D g)
    (hf' : A.Integral C f') (hg' : C.Integral D g')
    (h : g.comp f = g'.comp f') (v d) :
    (hg.barArrow v d).comp (hf.barArrow v d) = (hg'.barArrow v d).comp (hf'.barArrow v d) :=
  Spec.bar_square _ _ _ _ h _

variable {d : ℝ}

theorem Integral.barArrow_endo {f} (hf : A.Integral A f) (hi : Injective f) (v) (hd : 0 ≤ d) :
    Bijective (hf.barArrow v d) ∧
    ∀ X, (hf.barArrow v d).map (A.trace v d X) = A.trace v d (f.map X) := by
  let e : A.obj ≅ₒ A.obj := ⟨f, hi, Hom.surjective_of_injective hi rfl⟩
  have hl : LeftInverse e.symm.hom f := e.symm_apply_apply
  have k : A.Integral A e.symm.hom := hf.inverse hl e.apply_symm_apply le_rfl
  have i := ((hf.specialize v).bar_leftInverse (k.specialize v) hl d).injective
  exact ⟨⟨i, Hom.surjective_of_injective i rfl⟩, (hf.specialize v).bar_map_eq (k.specialize v) hl hd⟩

theorem Integral.barArrow_ker {f} (hf : A.Integral B f)
    (ha : A.Semistable) (hb : B.Semistable) (v) (hd : 0 ≤ d) :
    (hf.barArrow v d).ker = A.trace v d f.ker := by
  simpa using (ha.trace_comap hb hf (hf.specialize v) B.neutral_bot hd).symm

theorem Integral.barArrow_range {f} (hf : A.Integral B f)
    (ha : A.Semistable) (hb : B.Semistable) (v) (hd : 0 ≤ d) :
    (hf.barArrow v d).range = B.trace v d f.range := by
  simpa using (ha.trace_map hb hf (hf.specialize v) ha.top hd).symm

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
