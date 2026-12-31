module

public import OAI.NumberTheory.Langlands.Hyper.Extn.Boundary
public import OAI.NumberTheory.Langlands.Hyper.Descend
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Vanishing criterion for boundary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  [CharZero k] {A E B D : Sys k C}

namespace Extn

variable (e : Extn J A E B)

/-- If the boundary vanishes then f lifts after passage to sheaves.
Precisely: if E carries a coordinate in a sheaf D, there is a D-component for a lift
such that locally we can lift with this component. For example this implies existence
of an actual lift if E parametrizes pairs in B × D subject to a local condition.
See also `boundary_zero` for the converse. -/
lemma lift_coordinate (hD : IsSheaf J D) (q : E.Hom D) (f : L.Hom B)
    (h : e.boundary f = 0) :
    ∃ d : L.Hom D, ∀ X x, Loc J fun Y u =>
      ∃ y, e.p.app Y y = B.res u (f.app X x) ∧ q.app Y y = D.res u (d.app X x) := by
  have hr : ∃ S : Res J L, ∃ a, Over f S e.resolution a ∧ (e.proj.pre a).Null := by
    have hh := congrArg Subtype.val h
    obtain ⟨R,a,ha⟩ := exists_over f e.resolution
    rw [boundary_val, H.pre_roof ha] at hh
    obtain ⟨_,b,hb⟩ := (H.roof_eq_zero ..).mp hh
    exact ⟨_, a.pre b.hom, (fun X x => (ha X _).trans (congrArg (f.app X) (b.over X x))), hb⟩
  obtain ⟨R,a,ha,w,hw,ew⟩ := hr
  -- Correct a's E-component by the nullhomotopy w, obtaining an actual map to E.

  let b : R.toSys.Hom E :=
    Sys.Hom.mk (fun X => LinearMap.snd .. ∘ₗ a.app X - e.i.app X ∘ₗ w X)
      (fun {X Y} u x => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply]
        rw [map_sub, e.i.natural, hw.natural, ← a.natural]; rfl)
  have eb X x : b.app X x = (a.app X x).2 - e.i.app X (w X x) := rfl
  have hb X x : e.p.app X (b.app X x) = f.app X (R.ε.app X x) := by
    rw [eb, map_sub, e.zero, sub_zero]
    exact ha X x
  have bd X x : b.app X ((R.dg X).d x) = 0 := by
    rw [eb, ← a.comm]
    have e1 : (a.app X x).1 = w X ((R.dg X).d x) := (ew X x).trans (zero_add _)
    have e2 := two.d (-1) e.i X (a.app X x)
    change (e.resolution.dg X).d (a.app X x) = _ at e2
    rw [e2]
    exact sub_eq_zero.mpr (congrArg (e.i.app X) e1)
  obtain ⟨d,hd⟩ := R.descend hD (q.pre b) (fun X x => by
    rw [Cycle.pre_app, LinearMap.comp_apply, bd, map_zero])
  refine ⟨d, fun X x => (R.surj x).mono ?_⟩
  rintro Y u ⟨y,dy,ey⟩
  refine ⟨b.app Y y, ?_, ?_⟩
  · rw [hb,ey,f.natural]
  · rw [d.natural, ← ey, hd _ _ dy]; rfl

end Extn

end OAI.NumberTheory.Langlands.Hyper
