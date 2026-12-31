module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Quay
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.CoreAffine

/-! ## Reduction of voyages to perfect points via the core -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} (S : Shape R) {A : R.Alg} (l : ℕ∞)

lemma atlas_core :
    Function.Bijective ((S.atlas l).map (core.proj R.p A)) :=
  (Space.isIso_iff_bijective _).mp ((S.atlas_affine l).isIso_coreProj R.p) _

lemma arrow_core :
    Function.Surjective ((S.gd l).arr.map (core.proj R.p A)) := by
  have h : Function.Surjective ((S.permit l).map (core.proj R.p A)) :=
    ((Space.isIso_iff_bijective _).mp ((S.permit_affine l).isIso_coreProj R.p) _).2
  let e := (S.patrolMap l).arr
  have t := (Space.isIso_iff_bijective e).mp inferInstance
  intro x
  obtain ⟨a,ha⟩ := h (e.app x).1
  obtain ⟨b,hb⟩ := (S.atlas_core l).2 (e.app x).2
  obtain ⟨y,hy⟩ := (t _).2 (a,b)
  exact ⟨y,(t _).1 ((e.naturality _ y).trans (hy ▸ Prod.ext ha hb))⟩

variable {S}

private lemma retract_jet (A : R.Alg) :
    ∃ f, RingHom.comp f (R.jetMap l (core.proj R.p A)) = .id _ := by
  rw [Ground.jetMap,core.map_proj_self]
  let q := core.proj R.p (core R.p A)
  refine ⟨JetRing.map (inv q).hom.toRingHom, ?_⟩
  rw [←JetRing.map_comp]
  change JetRing.map (q ≫ inv q).hom.toRingHom = _
  rw [IsIso.hom_inv_id]; exact JetRing.map_id

namespace Rattle

variable {l} {r : S.Rattle}

lemma Joins.core
    {x : S.atlas l (core R.p A)} {y : r.dst.atlas l (core R.p A)}
    (j : r.Joins 0 ((S.atlas l).map (core.proj R.p A) x)
      ((r.dst.atlas l).map (core.proj R.p A) y)) :
    r.Joins 0 x y := by
  obtain ⟨f,hf⟩ := retract_jet l A
  let q := core.proj R.p A
  let b := R.jetMap l q
  have tag : f (R.tag l (0 : R.Coord A)) = R.tag l 0 := by
    have he : R.line.map q (0 : R.Coord _) = (0 : R.Coord A) := map_zero (core.map R.p q).hom
    rw [←he, ←R.map_tag, ←RingHom.comp_apply,hf]; rfl
  intro i
  have h : (r.tip i).Joins (fun _ => R.tag l 0)
      (VertexData.map f (VertexData.map b (x i)))
      (VertexData.map f (VertexData.map b (y i))) :=
    (j i).map f (fun _ => tag)
  change (r.tip i).Joins _ (VertexData.map (f.comp b) (x i)) (VertexData.map (f.comp b) (y i)) at h
  rw [hf] at h
  exact h

variable {l' m : ℕ∞} (k : S.Fits m l) (k' : r.dst.Fits m l')

lemma launch_core {i : R.I} {v w : List (Step R.n R.E)} {s : ℕ∞}
    (hv : (S.profile i).word = v) (hw : (r.dst.profile i).word = w)
    (hs : S.throttle m = s) (hs' : r.dst.throttle m = s)
    (x : (S.gd l).arr A) (y : (r.dst.gd l').arr A)
    (e : (Actor.lower (min_le_left l l') x.actor i).2 =
      (Actor.lower (min_le_right l l') y.actor i).2) :
    ((S.voyageMap k i hv hs).arr.app x).val.1 =
      ((r.dst.voyageMap k' i hw hs').arr.app y).val.1 := by
  let q := core.proj R.p A
  obtain ⟨x,rfl⟩ := S.arrow_core l x
  obtain ⟨y,rfl⟩ := r.dst.arrow_core l' y
  change (Actor.lower (min_le_left l l') (Actor.map q x.actor) i).2 =
    (Actor.lower (min_le_right l l') (Actor.map q y.actor) i).2 at e
  rw [Actor.lower_map,Actor.lower_map] at e
  obtain ⟨f,hf⟩ := retract_jet (min l l') A
  rw [Hom.naturality,Hom.naturality]
  refine congrArg ((isoJet ..).map q) (launch k k' hv hw hs hs' x y ?_)
  let a := (Actor.lower (min_le_left l l') x.actor i).2
  let b := (Actor.lower (min_le_right l l') y.actor i).2
  have h := congrArg (Gauge.map f) e
  let g := f.comp (R.jetMap _ q)
  change Gauge.map g a = Gauge.map g b at h
  unfold g q at h
  rw [hf] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
