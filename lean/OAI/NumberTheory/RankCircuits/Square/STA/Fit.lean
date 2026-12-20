/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing
public import OAI.NumberTheory.RankCircuits.Square.Curve
public import OAI.NumberTheory.RankCircuits.Rectangle.SectionPage
public import OAI.NumberTheory.RankCircuits.Rectangle.TrayPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

section

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X X' Y Y' : C.Obj}

namespace Portal

abbrev mount {U : X.Sub} (π : U.obj ⟶ₕ Y) : Portal X Y := ⟨U.obj,U.inc,π⟩

@[legal] theorem legal_mount : Legal (@mount G _ C) := by unfold mount; legal

theorem lattice_mount {U : X.Sub} (π : U.obj ⟶ₕ Y) :
    (mount π).lattice = U := U.inc_range

theorem valid_mount [C.Rolls] {U : X.Sub} (π : U.obj ⟶ₕ Y) {B : G.R}
    (h : X.rollIm B ≤ U) (hs : π.Surjective) (hk : π.ker = U.obj.rollIm B) :
    (mount π).Valid B where
  injective := U.inc_injective
  suffix_le := by rwa [lattice_mount]
  surjective := hs
  ker := hk

end Portal

theorem Mounts.maps {U : X.Sub} {V : X'.Sub}
    {π : U.obj ⟶ₕ Y} {π' : V.obj ⟶ₕ Y'} {f g} (h : Mounts f g π π') :
    (Portal.mount π).Maps (.mount π') f g := by
  obtain ⟨w,e⟩ := h
  rintro _ _ ⟨a,rfl,rfl⟩
  refine ⟨f.subMap U V w a, ?_, ?_⟩
  · change V.inc _ = f (U.inc a)
    simp
  · simpa using Hom.congr e a

namespace Yard.Stage

theorem pull_id (U : X.Sub) :
    (ofProj X (Hom.id _)).pull U = U.zone := by
  change ((Hom.id X).preimage U).zone = _
  congr 1
  ext; simp

theorem good_id (X : C.Obj) : (ofProj X (Hom.id _)).Good := by
  change (Hom.id X).Surjective
  intro _ a
  exact ⟨a,by simp⟩

theorem maps_via_id {π : X ⟶ₕ Y} {π' : X ⟶ₕ Y'} {f : Y ⟶ₕ Y'}
    (h : π' = f.comp π) :
    (ofProj _ π).Maps (ofProj _ π') (Knobs.id _) f := by
  refine ⟨.id _, ?_⟩
  change π'.comp (Hom.id X) = f.comp π
  rw [← h]
  ext; simp

end Yard.Stage
end

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {x y : ℝˢ} {A : z.mat}

theorem maps_vx {X Y : z.C.Obj} (π : z.V x ⟶ₕ X) (π' : z.V y ⟶ₕ Y)
    {f : X ⟶ₕ Y} (h : z.Pass x y A)
    (e : π'.comp (z.vx x y A) = f.comp π) :
    (Stage.ofProj _ π).Maps (.ofProj _ π') (z.track A) f := by
  obtain ⟨w,t⟩ := z.vx_wire h
  rw [t] at e
  exact ⟨Zone.desc_map _ _ _ w, e⟩

theorem maps_vy {p} {X Y : z.H.Obj} (π : z.V₂ x p ⟶ₕ X) (π' : z.V₂ y p ⟶ₕ Y)
    {f : X ⟶ₕ Y} (h : z.Pass x y A) (hp : z.Has p)
    (e : π'.comp (z.vy₂ p x y A) = f.comp π) :
    (Stage.ofProj _ π).Maps (.ofProj _ π') (z.track A) f := by
  obtain ⟨w,t⟩ := z.vy₂_wire hp h
  rw [t] at e
  exact ⟨Zone.desc_map _ _ _ w, e⟩

end Station
end OAI.NumberTheory.RankCircuits.Square
