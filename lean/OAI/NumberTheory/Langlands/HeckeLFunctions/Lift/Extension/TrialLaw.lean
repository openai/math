module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Trial
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Boundary
public import OAI.NumberTheory.Langlands.Hyper.Entry
public import OAI.NumberTheory.Langlands.Hyper.Fibers
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.HOneExact

/-!
# Trial laws and connecting homomorphism comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites Hyper

variable {k : Type} [CommRing k] {X : Display k}
  {P L : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup L] [Module ℝ L]
  (E : Extension X P) (s : L →ₗ[ℝ] E.GL)
  {W : Submodule ℝ L}

lemma trial_fibers (hD : Presheaf.IsSheaf X.J E.D) : (E.trial s).Fibers X.J where
  glue l {Y} S hs y over comp := by
    obtain ⟨d,hd,ud⟩ := (asSys_isSheaf hD).glue S hs (fun _ u g => (y u g).val.2)
      (fun _ _ u g v => congrArg (fun x => x.val.2) (comp u g v))
    have hm : (l,d) ∈ (E.lsub s).on Y := by
      refine E.lsub_local s _ _ (Locally.of_sieve hs (fun Z u g => ?_))
      have he : (y u g).val = (l,(asSys E.D).res u d) :=
        Prod.ext (over u g) (hd u g).symm
      change (l,(asSys E.D).res u d) ∈ _
      exact he ▸ (y u g).prop
    exact ⟨⟨_,hm⟩, ⟨rfl,fun _ u g => Subtype.ext (Prod.ext (over u g).symm (hd u g))⟩,
      fun x hx => Subtype.ext (Prod.ext hx.1 (ud _ (fun _ u g =>
        congrArg (fun z => z.val.2) (hx.2 u g))))⟩

/-- Availability of lifts with all labels on a chart. -/
def AllLifts (Y : X.Test) : Prop :=
  ∀ b, ∃ d, E.Lifted ((s b).1.app Y) (s b).2 d

variable {E s}

lemma AllLifts.pull {Y Z} (h : E.AllLifts s Y) (u : Z ⟶ Y) : E.AllLifts s Z := by
  intro b
  obtain ⟨d,hd⟩ := h b
  rw [← (s b).1.natural u]
  exact ⟨_,hd.res u⟩

lemma trial_abundant (h : ∀ Y, Locally Y fun Z _ => E.AllLifts s Z) :
    (E.trial s).Abundant X.J := by
  intro Y
  refine (locally_iff_loc.mp (h Y)).mono (fun Z _ hz b => ?_)
  obtain ⟨d,hd⟩ := hz b
  exact ⟨⟨(b,d),(E.mem_lsub s).mpr hd⟩,rfl⟩

lemma trial_has (h : (E.trial s).Abundant X.J) (b) : E.Has (s b) := by
  intro Y
  refine locally_iff_loc.mpr ((h Y).mono fun Z u hu => ?_)
  obtain ⟨x,rfl⟩ := hu b
  rw [show resm E.T u _ = _ from (s _).1.natural u]
  exact ⟨_,(E.mem_lsub s).mp x.prop⟩

/-- Computing the connecting maps using the trial or the original extension agrees. -/
lemma trial_boundary (h : ∀ b, E.Has (s b)) (l) :
    (E.trial_good s h).boundary l = (E.boundary ⟨s l,h l⟩ :
      ExtOne X.J (scalars ℝ _) (asSys E.A)) := by
  let lab (Y) : L →ₗ[ℝ] VAt E.Label Y :=
    ((Γₘ.eval Y).prodMap LinearMap.id).comp s
  let b : (fixed ℝ X.Test L).Hom (asSys E.B) :=
    Sys.Hom.mk (fun Y => (Γₘ.eval Y).comp
      ((E.sectionsB s h).comp ULift.moduleEquiv.toLinearMap))
      (fun u x => (E.sectionsB s h x.down).natural u)
  let r : (E.trial s).M.Hom (asSys E.C) :=
    Sys.Hom.mk (fun Y => ((lab Y).prodMap .id).restrict fun _ hx =>
      E.mem_csub.mpr ((E.mem_lsub s).mp hx))
      (fun u x => Subtype.ext (Prod.ext (Prod.ext ((s x.val.1).1.natural u) rfl) rfl))
  calc
    _ = ExtOne.post (asHom (𝟙 E.A)) ((E.trial_good s h).boundary l) :=
      (H1.post_id _).symm
    _ = E.seq.extn.boundary (b.pre (point l)) :=
      (E.trial_good s h).extn.natural E.seq.extn _ r b
        (fun Y _ => Subtype.ext (Prod.ext (map_zero (lab Y)) rfl)) (fun _ _ => rfl) _
    _ = E.seq.extn.boundary (asGlobal (E.sectionsB s h l)) :=
      congrArg _ (Cycle.ext fun Y x =>
        ((Γₘ.eval Y).comp (E.sectionsB s h)).map_smul x.down l)
    _ = _ := rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
