module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Net.Etale
public import OAI.NumberTheory.Langlands.AG.EQC.Basic

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space

open Clip

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime]
    {X : Space k} {G : GD X}

structure CrystalMap (M N : QC X) where
  map {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    M.obj x →ₗ[A] N.obj x
  nat {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    {x : X A} {y} (h : X.map φ x = y) (m) :
    N.map φ h (map x m) = map y (M.map φ h m)

variable [CharP k p] [PerfectRing k p] [ChartedAPI k]
    {M N : QC X}

lemma crystal_ext (cx : Charted X) {f g : M ⟶ N}
    (e : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (m),
      f.app x m = g.app x m) : f = g := by
  refine QC.hom_ext fun _ x m => QC.eq_of_fLocal
    (((Net.crystal_thick p cx).covers x).mono ?_)
  rintro _ φ ⟨a⟩
  have : PerfectRing a.ring p := a.good
  have h : f.appL (X.map φ x) = g.appL (X.map φ x) :=
    (M.isBC a.into a.eqn).ext fun _ => by simp [e]
  rw [← f.naturality, ← g.naturality]
  exact DFunLike.congr_fun h _

variable {p}

lemma CrystalMap.desc (cx : Charted X) (f : CrystalMap p M N) :
    ∃ g : M ⟶ N, ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (m),
      g.app x m = f.map x m := by
  let t := Net.crystal p X
  let u {A} (x : X A) (a : t.Earlier x) :=
    (M.isBC a.into a.eqn).lift ((N.mapL a.into a.eqn).comp (@map _ _ _ _ _ _ f _ a.good a.point))
  have val {A} (x : X A) (a : t.Earlier x) (m) :
      u x a (M.map a.into a.eqn m) =
      N.map a.into a.eqn (@map _ _ _ _ _ _ f _ a.good _ m) := IsBC.lift_apply ..
  obtain ⟨g,h⟩ := (Net.crystal_thick p cx).desc_hom (𝟙 X) u (by
    intro _ _ φ x a m
    let b := a.send φ rfl
    suffices (N.mapL φ rfl).comp (u x a) = (u _ b).comp (M.mapL φ rfl) from
      DFunLike.congr_fun this m
    refine (M.isBC a.into a.eqn).ext fun v => ?_
    simp only [QC.mapL_apply,LinearMap.comp_apply,val,QC.map_map]
    exact (val _ b v).symm) (by
    rintro _ x a b ⟨ψ,h,h'⟩
    have : PerfectRing a.ring p := a.good
    have : PerfectRing b.ring p := b.good
    have map (P : QC X) m : P.map a.into a.eqn m =
        P.map b.into b.eqn (P.map ψ h m) := by
      rw [P.map_map]
      exact QC.map_congr h'.symm
    refine (M.isBC a.into a.eqn).ext fun v => ?_
    erw [QC.mapL_apply,val,map N,map M,val,f.nat])
  refine ⟨g, fun x m => ?_⟩
  let a : t.Earlier x := t.itself (show PerfectRing _ p by infer_instance)
  rw [h x a]
  have e := val x a m
  simp [a, Net.itself] at e
  exact e
section

omit [CharP k p] [PerfectRing k p] [ChartedAPI k] [Fact p.Prime]
variable {E L : EQC G}

private def cross (E : EQC G) :
    (QC.pull G.src).obj E.val ⟶ (QC.pull G.tgt).obj E.val :=
  QC.Hom.mk' (fun a => E.act (a := a) ⟨rfl,rfl⟩)
    fun φ h v => (E.map_act φ _ _ _ _ h v).symm

structure Vocal (p : ℕ) (E L : EQC G) extends CrystalMap p E.val L.val where
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a}
    (h : G.Edge a x y) (m) : map y (E.act h m) = L.act h (map x m)
  bij {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    Function.Bijective (map x)

private def Vocal.symm (f : Vocal p E L) : Vocal p L E where
  map x := (LinearEquiv.ofBijective _ (f.bij x)).symm
  nat φ x y h m := (f.bij y).injective (by
    rw [← f.nat]
    simp)
  act h m := (f.bij _).injective (by rw [f.act]; simp)
  bij x := LinearEquiv.bijective _

private lemma Vocal.inv (f : Vocal p E L)
    {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) m :
    f.symm.map x (f.map x m) = m := (LinearEquiv.ofBijective _ (f.bij x)).symm_apply_apply m

end

variable {E L : EQC G}

set_option backward.isDefEq.respectTransparency.types false in
private lemma Vocal.desc (f : Vocal p E L)
    (cx : Charted X) (ca : Charted G.arr) :
    ∃ g : E ⟶ L, ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (m),
      g.hom.app x m = f.map x m := by
  obtain ⟨g,h⟩ := f.toCrystalMap.desc cx
  refine ⟨⟨g,?_⟩, h⟩
  have e : cross E ≫ (QC.pull G.tgt).map g = (QC.pull G.src).map g ≫ cross L := by
    apply crystal_ext p ca
    intro _ _ a m
    rw [QC.comp_app,QC.comp_app,QC.pull_map_app,QC.pull_map_app,h,h]
    exact f.act (a := a) ⟨rfl,rfl⟩ _
  rintro _ _ _ a ⟨rfl,rfl⟩ m
  exact congrArg (fun c => c.app a m) e

lemma Vocal.iso (f : Vocal p E L)
    (cx : Charted X) (ca : Charted G.arr) :
    Nonempty (E ≅ L) := by
  obtain ⟨g,h⟩ := f.desc cx ca
  obtain ⟨g',h'⟩ := f.symm.desc cx ca
  refine ⟨g,g',?_,?_⟩ <;> apply EQC.hom_ext <;> apply crystal_ext p cx <;> intro _ _ x m
  · rw [EQC.comp_hom,QC.comp_app,h,h',f.inv]
    rfl
  · rw [EQC.comp_hom,QC.comp_app,h,h']
    exact (LinearEquiv.ofBijective _ (f.bij x)).apply_symm_apply m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
