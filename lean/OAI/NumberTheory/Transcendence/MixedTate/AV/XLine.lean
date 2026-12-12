module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XRegular
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XGermEval
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtEval

/-!
# Evaluation of algebraic one-forms along exponentials

* Invariant forms from Lie functionals.
* Arbitrary global regular one-forms on good groups, if additive:
  the evaluation then agrees with one Lie functional, also determining
  relative periods along lines between points.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Opposite Analytic Form Geo Module Invariant

variable {k : Type} [Field k] {G : AGp (Sp k)} {s : (Sp k).pt ℂ}

/-- A line through a complex point. -/
def realLine (b : G.pt s) (v : G.Lie s) (t : ℝ) : G.pt s :=
  b + G.exp s (t • v)

def algLine (b : G.pt s) (v : G.Lie s) (t : ℝ) : G.alg.pt s :=
  G.rawEquiv s (realLine b v t)

/-- Evaluation along real lines gives a specified Lie functional. -/
def LineEval (α : Form (G.alg.pt s)) (L : Dual ℂ (G.Lie s)) : Prop :=
  ∀ (b : G.pt s) v t,
    Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval (algLine b v) t) = L v

variable [ExpTheory]

lemma smooth_realLine (b : G.pt s) (v : G.Lie s) (t : ℝ) :
    SmoothAt (realLine b v) t := by
  unfold realLine
  fun_prop

lemma smooth_algLine (b : G.pt s) (v : G.Lie s) (t : ℝ) :
    SmoothAt (algLine b v) t :=
  (regAt_rawEquiv _).comp (smooth_realLine b v t)

namespace Line

attribute [local instance] stalkAlgebra

variable (b : G.pt s) (v : G.Lie s) (t : ℝ)

open DualNumber

def sampler : (Invariant.stalk G (realLine b v t).val.support).Forms
    →ₛₗ[(realLine b v t).val.evalOs] ℂ :=
  let e : (Invariant.stalk G (realLine b v t).val.support).Forms →+* Ext ℝ :=
    algEval rfl (smooth_algLine b v t)
  let l := Ext.eval (fun _ : Fin 1 => (1 : ℝ))
  { l.toAddMonoidHom.comp e.toAddMonoidHom with
    map_smul' := fun a w => by
      change l (e (a • w)) = _
      have he : e ((Invariant.stalk G (realLine b v t).val.support).of a) =
          algebraMap ℂ _ ((realLine b v t).val.evalOs a) := algEval_of ..
      rw [Diff.smul_def, map_mul, he, ← Algebra.smul_def, map_smul]; rfl }

lemma sampler_Dx (f : G.alg.X.Raw) (hf : G.alg.X.RegAt (realLine b v t).val.support f) :
    sampler b v t ((Invariant.stalk G (realLine b v t).val.support).Dx
        (f (realLine b v t).val.support)) = (translate (realLine b v t) v).raw f := by
  refine (congrArg (Ext.eval (fun _ : Fin 1 => (1 : ℝ)))
    (algEval_Dx rfl (smooth_algLine b v t) hf)).trans ?_
  rw [Ext.eval_ι]
  let g (a) := (realLine b v a).val.eval f
  have hv : HasDerivAt (fun a => a • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  have h :=
    ((hasFDerivAt_add_exp b (t • v) f hf).restrictScalars ℝ).comp_hasDerivAt t hv
  change fderiv ℝ g t 1 = _
  exact h.deriv

lemma sample_raw (ℓ : Dual k G.ratLie) :
    sampler b v t (Invariant.raw G ℓ (realLine b v t).val.support) = extendDual s ℓ v := by
  let x := (realLine b v t).val.support
  let p := G.liftDual s (realLine b v t) + v.dualPt
  have ps : p.val.support = x := by
    rw [← p.val.support_map (red ℂ), ← val_redDual]
    simp [p,x]
  let q := p.val.evalOs' _ ps
  have qe : (stalkPt G x).val.map q = p.val :=
    Scheme.pt.ptOs_map_evalOs' _ _ ps
  have qbase : (Invariant.s k (Stalk G x)).map q = thick s := by
    rw [← (stalkPt G x).property, ← Scheme.pt.pt_map, qe, pt.property]
  have : RingHomCompTriple (RingHom.id ((fam G).total.X.𝒪.stalk x))
      (realLine b v t).val.evalOs (realLine b v t).val.evalOs := ⟨rfl⟩
  let g : Ω[(Stalk G x)⁄k] →ₛₗ[(realLine b v t).val.evalOs] ℂ :=
    (sampler b v t).comp ((Invariant.stalk G x).ι.comp (stalkRel G x).kaehler)
  refine (eval_invariant ℓ (stalkPt G x) g q qbase ?_).trans ?_
  · intro a
    obtain ⟨f,hf,rfl⟩ := G.alg.X.exists_regAt a
    rw [show q (f x) = _ from (p.val.eval_def' x ps f).symm, show p = _ from rfl,
      eval_liftDual_add]
    unfold g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Relative.kaehler_D, Diff.ι_dx,
      sampler_Dx b v t _ hf]
    rfl
  · rw [show G.map q qbase (stalkPt G x) = p from pt.ext (by rw [val_map,qe])]
    simp [p]

end Line

/-- Value at a line direction. -/
def lineValue (α : Form (G.alg.pt s)) (b : G.pt s) (v : G.Lie s) (t : ℝ) : ℂ :=
  Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval (algLine b v) t)

/-- Form `α` is the smooth image of global algebraic form `w`. -/
def ImageForm (w : ((NΓ k).obj (op G.alg)).E 1) (α : Form (G.alg.pt s)) : Prop :=
  ∀ x, α.raw x = (algStalkForm G.alg x).f ((fam G).rawVal 1 w x.val.support)

variable {w : ((NΓ k).obj (op G.alg)).E 1} {α : Form (G.alg.pt s)}

lemma ImageForm.lineValue_eq (h : ImageForm w α) (b : G.pt s) (v : G.Lie s) (t : ℝ) :
    lineValue α b v t =
      Line.sampler b v t ((fam G).rawVal 1 w (realLine b v t).val.support) :=
  congrArg _ (algEval_eq rfl (smooth_algLine b v t) α _ (h _)).symm

lemma lineEval_invariantForm (ℓ : Dual k G.ratLie)
    (h : ImageForm (G.invariantForm ℓ) α) :
    LineEval α (extendDual s ℓ) := by
  intro b v t
  rw [← lineValue, h.lineValue_eq, rawVal_invariantForm, Line.sample_raw]

lemma ImageForm.lineEval_of_const (im : ImageForm w α) (good : G.Good)
    (const : ∀ b b' v t, lineValue α b v t = lineValue α b' v t) :
    ∃ L, LineEval α L := by
  let e := Module.finBasis k G.ratLie
  obtain ⟨c,-,eqn⟩ := expansion G good w e
  refine ⟨∑ i, (0 : G.pt s).val.eval (c i) • extendDual s (e.coord i), fun b v t => ?_⟩
  let b' := -G.exp s (t • v)
  have zero : realLine b' v t = 0 := neg_add_cancel _
  rw [← lineValue, const b b', im.lineValue_eq, eqn, Finset.sum_apply,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let x := (realLine b' v t).val.support
  change Line.sampler b' v t ((Invariant.stalk G x).of (c i x) *
    Invariant.raw G (e.coord i) x) = _
  rw [← Diff.smul_def, LinearMap.map_smulₛₗ, Line.sample_raw,
    LinearMap.smul_apply, ← zero]
  rfl

abbrev pullForms (s : (Sp k).pt ℂ) {X Y : SchFT k} (f : X ⟶ Y) :
    Form (Y.pt s) →ₐ[ℂ] Form (X.pt s) :=
  pullGlobal f.pt (fun x => (((SFT.anPlotFunctor s).map f).regAt x).smoothAt)

lemma ImageForm.lineEval_of_add (im : ImageForm w α) (good : G.Good)
    (add : pullForms s G.addHom α =
      pullForms s (SFT.fst ..) α + pullForms s (SFT.snd ..) α) :
    ∃ L, LineEval α L := by
  refine im.lineEval_of_const good fun b b' v t => ?_
  let p (u : ℝ) := SFT.pairPt (G.rawEquiv s (b-b')) (algLine b' v u)
  have hp : SmoothAt p t :=
    (regAt_rawEquiv _).comp
      (regAt_pairPt (p := fun _ => b-b') regAt_const (smooth_realLine b' v t))
  have ep : G.addHom.pt ∘ p = algLine b v := by
    funext u
    simp only [Function.comp_apply, p, algLine, pair_add, realLine, ← add_assoc, sub_add_cancel]
  have p₁ : (SFT.fst ..).pt ∘ p = fun _ => G.rawEquiv s (b-b') := by ext; simp [p]
  have p₂ : (SFT.snd ..).pt ∘ p = algLine b' v := by ext; simp [p]
  have e := congrArg (fun z => z.eval p t) add
  unfold pullForms at e
  simp only [eval_add, eval_pullGlobal hp, ep, p₁, p₂, eval_const] at e
  rw [lineValue, e, map_add, Ext.HasDeg.eval_eq_zero (Ext.hasDeg_algebraMap _) _ (by decide),
    zero_add]
  rfl

end OAI.NumberTheory.Transcendence.AGp
