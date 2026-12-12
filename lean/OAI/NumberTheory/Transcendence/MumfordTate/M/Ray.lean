module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Walk
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkIsBeacon
import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkProbe

/-!
# Ray transport

A beam restricts compatibly with walks at the cusp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

open AlgebraicGeometry Betti Curves

variable (S : Stage) {R : Type} [CommRing R]
variable {k : Type} [CommRing k] [Algebra ℚ k] {s : k →+* ℂ} {x : k} {z : S.base.plane}

omit [Algebra ℚ k] in
lemma end_region (p : Path S.base.anchor z) (hp : S.base.InCusp p) (hx : s x = (z : ℂ)) :
    s x ∈ S.region := by
  rw [hx]
  simpa using S.path_region hp 1

lemma walk_ray [StiffGeometry] (p : Path S.base.anchor z) (hp : S.base.InCusp p)
    (hx : s x = (z : ℂ)) (y : S.BeamSpace R) :
    S.walk R s x hx (.mk p) (S.hereRay y) = S.ray s x (S.end_region p hp hx) y := by
  obtain ⟨z,_⟩ := z
  change s x = z at hx
  subst z
  exact S.walk_aff R rfl p (qProbe S.region)
    ⟨_, p.continuous.subtype_val.subtype_mk (S.path_region hp)⟩ (fun _ => rfl)
    (p := ⟨_, S.anchor_region⟩) (p' := ⟨_, S.end_region p hp rfl⟩)
    rfl rfl (Subtype.ext (congrArg (fun z : S.base.plane => z.val) p.source))
    (Subtype.ext (congrArg (fun z : S.base.plane => z.val) p.target)) y

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
