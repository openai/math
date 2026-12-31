module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.TrialLaw
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.ReductionExtension
import OAI.NumberTheory.Langlands.Hyper.ExtOne.OneMono

/-!
# First cohomology under reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites Hyper

variable {k : Type} [CommRing k] {X : Display k}
  {P L : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup L] [Module ℝ L]
  (E : Extension X P) (s : L →ₗ[ℝ] E.GL)
  {W : Submodule ℝ L}

variable (K : VSub E.D)

/-- Embedding into the original first cohomology group, via inclusion of the
coefficient subsheaf (under tightness). -/
def H1incl : H1 X.J (E.reduce K).A →ₗ[ℝ] H1 X.J E.A :=
  H1.post (E.reduceIncl K).onA.hom

lemma H1incl_boundary (x) : E.H1incl K ((E.reduce K).boundary x) =
    E.boundary ((E.reduceIncl K).validMap x) := by
  erw [H1incl,← H1.map_id_functor]
  exact (E.reduceIncl K).boundary Lifts.id x

variable {E K}

/-- Cycles above a fixed scalar specify a system of compatible representatives. -/
private lemma ready_of_res (ht : K.IsLocal) (R : Res X.J (scalars ℝ _))
    (w : R.toSys.Hom (asSys E.D))
    (hd : ∀ Y x, w.app Y ((R.dg Y).d x) ∈ K.on Y)
    (hs : ∀ Y x, ∃ t, E.Lifted t 0 (w.app Y x))
    {Y x} (hx : (R.dg Y).d x = 0) : E.Ready K 0 (w.app Y x) := by
  let c := R.ε.app Y x
  have key Z z (dz : (R.dg Z).d z = 0) (ez : R.ε.app Z z = 0) : w.app Z z ∈ K.on Z := by
    refine ht Z _ (locally_iff_loc.mpr ((R.acyclic z dz ez).mono ?_))
    rintro V u ⟨v,hv⟩
    rw [show resm E.D u _ = _ from w.natural u z,← hv]
    exact hd V v
  let r : Reps K := {
    has := fun {Z} d => ∃ z, (R.dg Z).d z = 0 ∧ R.ε.app Z z = c ∧ d = w.app Z z
    res := by
      rintro Z V u _ ⟨z,hz,ez,rfl⟩
      exact ⟨R.res u z,by rw [R.d_res,hz,map_zero],by rw [R.ε_res,ez]; rfl,w.natural u z⟩
    loc := fun Z => locally_iff_loc.mpr ((R.surj (X := Z) c).mono fun _ _ ⟨z,hz,ez⟩ =>
      ⟨_,z,hz,ez,rfl⟩)
    diff := by
      rintro Z _ _ ⟨z,hz,ez,rfl⟩ ⟨v,hv,ev,rfl⟩
      rw [← map_sub]
      exact key Z _ (by rw [map_sub,hz,hv,sub_self]) (by rw [map_sub,ez,ev,sub_self])
  }
  refine ⟨r,?_,x,hx,rfl,rfl⟩
  rintro Z _ ⟨z,-,-,rfl⟩
  exact hs Z z

lemma H1incl_injective (h : E.Tight K) : Function.Injective (E.H1incl K) := by
  refine ExtOne.post_injective_of_res (asHom (E.reduceIncl K).onA.hom)
    (fun _ _ _ e => Subtype.ext (by have := congrArg Subtype.val e; exact this)) ?_
  intro R w wd Y x hx
  have hr : E.Ready K 0 (w.app Y x).val := by
    refine ready_of_res h.saturated R ((asHom E.asub.incl).pre w)
      (fun Z z => ?_) (fun Z z => ⟨0,E.mem_asub.mp (w.app Z z).prop⟩) hx
    obtain ⟨v,hv⟩ := wd Z z
    change (w.app Z _).val ∈ K.on Z
    rw [← hv]
    exact (h.asub_iff.mp v.prop).2
  exact ⟨⟨_,h.asub_iff.mpr ⟨(w.app Y x).prop,h.mem hr⟩⟩,rfl⟩

variable {s}

/-- The connecting map in the unreduced coefficients is the image of the trial
boundary for the reduction. -/
lemma trial_boundary_incl (h : ∀ b, (E.reduce K).Has (s b)) (l) :
    E.H1incl K (((E.reduce K).trial_good s h).boundary l) =
      E.boundary ⟨s l,(E.reduceIncl K).has (h l)⟩ := by
  rw [trial_boundary h]
  exact E.H1incl_boundary ..

lemma reduced_abundant {Y : X.Test} (hc : E.Chart K Y)
    (ha : ∀ b, ∃ d, E.Presented ((s b).1.app Y) (s b).2 d) :
    ((E.reduce K).trial s).Abundant X.J := by
  have h : (E.reduce K).AllLifts s Y := fun b =>
    let ⟨_,hb⟩ := ha b
    ⟨_,(hc.presented.mpr hb).lifted⟩
  exact trial_abundant fun _ => Locally.all fun Z _ => h.pull (hc.reaches Z).some

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
