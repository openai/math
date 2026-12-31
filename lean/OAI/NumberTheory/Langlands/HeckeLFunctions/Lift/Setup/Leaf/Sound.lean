module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Connect
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.ReduceOne

/-!
# Reduced coefficients and the powers theorem interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

open Hyper

/-- The reduced trial. -/
abbrev trial (l : U.Leaf V) : Trial ℝ D.Test (PSquare ℝ V × P) :=
  U.red.trial l.label

def Ready.solve (r : l.Ready X) : l.trial.Solve l.domain :=
  U.red.trial_solve l.label (l.emit.comp l.domain.subtype)
    (fun b => Extension.global_reduce_iff.mpr (r.globalLift b.prop))

lemma Ready.solve_val (r : l.Ready X) (Y b) :
    (r.solve.y Y b).val = (b.val,(l.emit b.val).app Y) := rfl

/-- Conclusions of thm:powers (lift is `Ready.print` on the domain, with
presentation `Ready.print_presented`; both lift and boundary are natural under
`Transports`); also col:reduction (`Chart` includes reduction of presentations,
`global_reduce_iff` gives reduction of global lifts). -/
structure Sound (r : l.Ready X) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (wT : PSquare ℝ V →L[ℝ] W) (wP : P →ₗ[ℝ] W) : Prop
    extends l.Match wT wP where
  kernel : LinearMap.ker r.boundary = l.domain
  zero_iff (t p) : r.boundary (t,p) = 0 ↔ wT t = wP p
  product_iff (t p) : r.product t = r.cycle p ↔ wT t = wP p
  forms : Function.Injective (l.formsAt X)
  tensor : Function.Injective l.tensor
  chart : U.ext.Chart U.star X
  tight : U.ext.Tight U.star
  reduction (S) : U.ext.IsReduction U.star l.label S ↔ S = U.red.lsub l.label
  split : ∃ g : _ →ₗ[ℝ] VAt (U.red.L l.label) X, (U.red.tag l.label X).comp g = LinearMap.id
  coeff : Function.Injective (U.ext.H1incl U.star)
  good : l.trial.Good D.J
  abundant : l.trial.Abundant D.J
  fibers : l.trial.Fibers D.J
  columns : l.trial.Detected D.J l.domain
  incl (b) : U.ext.H1incl U.star (good.boundary b) = r.boundary b

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {wT : PSquare ℝ V →L[ℝ] W} {wP : P →ₗ[ℝ] W}

/-- From local lifts, detection and attainment. -/
lemma Match.sound [IsSite D] [U.Good]
    (h : l.Match wT wP) (r : l.Ready X)
    (chart : U.ext.Chart U.star X) (tight : U.ext.Tight U.star)
    (det : U.Detective X (l.forms.restrictScalars ℝ) wT) :
    Sound r wT wP :=
  have ha : l.trial.Abundant D.J :=
    Extension.reduced_abundant chart (fun b => r.localLift b.1 b.2)
  have hh : ∀ b, U.red.Has (l.label b) := Extension.trial_has ha
  { toMatch := h
    kernel := h.ker r
    zero_iff := h.boundary_zero_iff r
    product_iff := h.product_eq_cycle_iff r
    forms := det.forms
    tensor := det.patterns
    chart := chart
    tight := tight
    reduction S := ⟨fun e => e.unique tight, fun e => by
      rw [e]; exact Extension.reduction _ tight hh⟩
    split := Extension.local_split _ fun b =>
      let ⟨_,hb⟩ := r.localLift b.1 b.2
      ⟨_,(chart.presented.mpr hb).lifted⟩
    coeff := Extension.H1incl_injective tight
    good := U.red.trial_good _ hh
    abundant := ha
    fibers := U.red.trial_fibers _ U.ds_sheaf
    columns :=
      let ⟨_,_,d⟩ := h.detected
      ⟨_,_,fun i x hx => (h.domain _ _).mpr (d i x hx)⟩
    incl b := (Extension.trial_boundary_incl hh b).trans (r.boundary_def b).symm }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
