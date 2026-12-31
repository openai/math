module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.GeometryBasic

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.BShortOps
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Graph and vertical branch in full incidence

They are zeros of two composable line maps with zero composite; off
either branch the other includes with unchanged structure.
-/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

namespace Inc.Center

variable {M : QC U} {X : Line U} {a : M ⟶ X.sheaf} {z : T ⟶ U}
  (C : Inc.Center X a z)
include C

lemma surj (x : U A) (hx : ∀ q, point x q ∈ outside z) :
    Function.Surjective (a.app x) :=
  surj_outside X a (fun _ y => (C.range y).mpr) x hx

lemma on {x : U A} (h : (zeros a).mem x) : ∃! t, z.app t = x := by
  have := C.mono
  obtain ⟨t, rfl⟩ := (C.range x).mpr h
  exact ⟨t, rfl, fun _ e => app_injective z e⟩

end Inc.Center

namespace Frame.Extension

open Langlands

variable {F : Frame m U} (R : F.Extension)

@[expose] def g : (F.y.X.pull R.π).sheaf ⟶ R.D.sheaf :=
  (QC.pull R.π).map R.i ≫ Inc.q R.alpha

private def j : R.D.sheaf ⟶ (F.x.X.pull R.π).sheaf := Inc.h R.alpha

private lemma j_g (x : R.I A) (v) : R.j.app x (R.g.app x v) = 0 := by
  let y := x.1.base
  have h : R.p.app y (R.i.app y v) = 0 :=
    congrArg (·.app y v) R.short.zero
  refine (Inc.h_q R.alpha x (R.i.app y v)).trans ?_
  change F.alpha.app y (R.p.app y (R.i.app y v)) = 0
  rw [h, QC.Hom.app_zero]

private lemma vert_zero : Inc.Center (F.x.X.pull R.π) R.j R.vert where
  mono := R.center.closed_exc.mono
  range := fun _ => R.center.exc_iff

lemma graph_zero : Inc.Center R.D R.g R.graph where
  mono := by
    refine (Space.mono_iff_injective _).mpr fun _ x y h => Subtype.ext ?_
    have h' := congrArg Subtype.val h
    exact Grass.pre_injective R.surjective h'
  range _ x := by
    let f := Grass.pre 1 R.surjective
    have E : x ∈ Set.range R.graph.app ↔ x.1 ∈ Set.range f.app := by
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y.1, rfl⟩
      · obtain ⟨x, hx⟩ := x
        change x ∈ Set.range f.app → _
        rintro ⟨y, rfl⟩
        exact ⟨⟨y, (Inc.pre_iff F.alpha R.surjective y).mp hx⟩, rfl⟩
    rw [E, Grass.mem_range_pre, ← Grass.ker_q]
    have e := R.short.appSEPair.exact x.1.base
    constructor
    · exact fun h v => h ((e _).mpr ⟨v, rfl⟩)
    · intro h v hv
      obtain ⟨w, rfl⟩ := (e v).mp hv
      exact h w

lemma off_graph : IsoOver R.vert (outside R.graph) := by
  intro A x hx
  refine R.vert_zero.on (fun v => ?_)
  obtain ⟨w, rfl⟩ := R.graph_zero.surj x hx v
  exact R.j_g x w

lemma off_vert : IsoOver R.graph (outside R.vert) := by
  intro A x hx
  have s : Function.Surjective (R.j.appL x) := R.vert_zero.surj x hx
  have i : Function.Injective (R.j.app x) :=
    (R.D.isLine x).injective_of_surjective ((F.x.X.pull R.π).isLine x) s
  exact R.graph_zero.on (fun v => i ((R.j_g x v).trans (R.j.app_zero x).symm))

lemma intersection : IsPullback F.exc R.exc R.graph R.vert :=
  IsPullback.of_bot (v₂₁ := R.base) (v₂₂ := R.π) (h₃₁ := F.z)
    F.center.pb R.exc_square R.center.pb

private lemma exc_iff (x : R.V A) :
    x ∈ Set.range R.exc.app ↔ (Inc.zeros R.g).mem (R.vert.app x) := by
  rw [← R.graph_zero.range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, R.intersection.w_app y⟩
  · rintro ⟨w, e⟩
    obtain ⟨y, -, h⟩ := R.intersection.exists_app w x e
    exact ⟨y, h⟩

@[expose] def RegularVert : Prop :=
  Inc.RegularMap ((F.y.X.pull R.π).pull R.vert) (R.D.pull R.vert)
    ((QC.pull R.vert).map R.g)

lemma RegularVert.cut {R : F.Extension} (h : R.RegularVert) :
    Cut R.exc (-Pic.pull R.vert (-R.D.cls + Pic.pull R.π F.x.X.cls)) := by
  have e : Pic.pull R.vert (Pic.pull R.π F.x.X.cls) = ((F.y.X.pull R.π).pull R.vert).cls :=
    congrArg (Pic.pull R.base) F.sameZ
  rw [map_add, e, map_neg, neg_add_rev, neg_neg]
  apply Inc.RegularMap.cut h
  · exact inferInstanceAs (Mono (Grass.pre 1 (R.surjective.pull F.z)))
  · exact fun _ => R.exc_iff

end Frame.Extension
end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
