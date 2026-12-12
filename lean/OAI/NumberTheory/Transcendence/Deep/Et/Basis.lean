module

public import OAI.NumberTheory.Transcendence.Deep.Et.Site
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Affine étale neighborhood towers
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y : Scheme.{0}}

/-- A directed tower of pointed affine étale neighborhoods,
cofinal for taking stalks.

The key property `dominates` says that any pointed étale map into
a stage is dominated by some transition map into that stage.
-/
structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    trans h₂ ≫ trans h₁ = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : trans h ≫ map i = map j
  pt_trans {i j : Idx} (h : i ≤ j) : (pt j).hom ≫ trans h = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, g ≫ f = trans h ∧ (pt j).hom ≫ g = t.hom

namespace AffineBasis
attribute [instance] order directed nonempty cr et
attribute [simp] trans_id
attribute [reassoc (attr := simp)] trans_comp trans_map pt_trans

variable {x : X.GeomPt} (B : x.AffineBasis)

lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, g ≫ f = B.map i ∧ (B.pt i).hom ≫ g = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, g ≫ pullback.snd _ _, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..

end AffineBasis

/-- A small family of affine étale neighborhoods providing Zariski covers
of all étale charts. -/
structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ g ≫ f = map i ∧ y ∈ Set.range g

attribute [instance] SmallAtlas.cr SmallAtlas.et

set_option backward.isDefEq.respectTransparency false in
instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk (g ≫ f)
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := inferInstanceAs (IsIso h.hom.left)
  refine ⟨i, l ≫ g, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩

namespace SmallAtlas

variable (A : SmallAtlas X) (x : X.GeomPt)

/-- Category of pointed neighborhoods in a small atlas. -/
structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)

namespace Nbhd
variable {A x}

abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i

@[ext]
structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : left ≫ N.map = M.map
  fac : M.pt.hom ≫ left = N.pt.hom

attribute [reassoc (attr := simp)] Hom.w Hom.fac

instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨f.left ≫ g.left, by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

variable (A)

private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, g ≫ f = N.map ∧ N.pt.hom ≫ g = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩

variable {A}

private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      g ≫ f = u.left ∧ M.pt.hom ≫ g = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := f ≫ N.map)
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨g ≫ f, by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac

instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨g ≫ pullback.snd _ _, ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change a.left ≫ u.left = a.left ≫ v.left
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]

private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, v ≫ f = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F (F.map p ≫ g ≫ f) (F.map q)
  exact ⟨k, t ≫ q, F.map t ≫ F.map p ≫ g, by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩

open Opposite

variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, q.left ≫ g, ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]

end Nbhd
end SmallAtlas

instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x

def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty

end OAI.NumberTheory.Transcendence.OverPoint
