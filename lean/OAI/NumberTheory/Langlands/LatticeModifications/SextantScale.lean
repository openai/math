module

public import OAI.NumberTheory.Langlands.ResidueBundle

/-!
# Scaling on residue bundles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}
  [PerfectRing A p] [PerfectRing B p]

namespace lat

lemma residue_surj {x : lat p k n A} {L : Lat p n A} (h : L.pt = x) :
    Function.Surjective (residue h) := by
  obtain rfl := lattice_eq h
  exact (universal p k n).residue_surj x

lemma residue_move {x : lat p k n A} {y : lat p k n B}
    {L : Lat p n A} {M : Lat p n B} (φ : A ⟶ B)
    (e : (lat p k n).map φ x = y) (hx : L.pt = x) (hy : M.pt = y) (v : L.sub) :
    ∃ w : M.sub, w.val = Lat.mapVec φ.hom.toRingHom v ∧
      (red p k n).map φ e (residue hx v) = residue hy w := by
  have hm : L.map φ.hom.toRingHom = M :=
    Lat.pt_bijective.1 ((Lat.pt_map φ L).trans (by rw [hx,e,hy]))
  subst M
  exact ⟨L.baseMap _ v,rfl,map_residue _ _ _ _ _ _ (fun _ => rfl)⟩

abbrev film (a : X ⟶ lat p k n) : QC X := (QC.pull a).obj (red p k n)

lemma film_rank (a : X ⟶ lat p k n) : (film a).HasRank n :=
  fun {_} x => hasRank_red p k n (a.app x)

/-- The scaled lattice lands inside. -/
def Lands (i : ℤ) (a b : X ⟶ lat p k n) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A),
    ∀ v ∈ (lattice (a.app x)).sub, Lat.scale i v ∈ (lattice (b.app x)).sub

variable [PerfectLocal p X] {a b : X ⟶ lat p k n} {i : ℤ} (h : Lands i a b)
include h

namespace Lands

lemma exists_slide :
    ∃ g : film a ⟶ film b, ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) v,
      g.app x (residue (pt_lattice _) v) = residue (pt_lattice _) ⟨_,h A x _ v.2⟩ := by
  let f {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
      (film a).obj x →ₗ[A] (film b).obj x :=
    (isBC_residue (pt_lattice (a.app x))).lift ((residue (pt_lattice (b.app x))).comp
      (((Lat.scale i).toLinearMap.restrictScalars (WittVector p A)).restrict (h A x)))
  have hf {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v) :
      f x (residue (pt_lattice _) v) = residue (pt_lattice _) ⟨_,h A x _ v.2⟩ := by
    exact (isBC_residue (pt_lattice (a.app x))).lift_apply
      ((residue (pt_lattice (b.app x))).comp
        (((Lat.scale i).toLinearMap.restrictScalars (WittVector p A)).restrict (h A x))) v
  obtain ⟨g,hg⟩ := QC.exists_perfectHom p f (by
    intro A B _ _ x y φ e m
    obtain ⟨v,rfl⟩ := residue_surj (pt_lattice (a.app x)) m
    obtain ⟨w,hw,k⟩ := residue_move φ (by rw [← a.naturality,e])
      (pt_lattice (a.app x)) (pt_lattice (a.app y)) v
    change (film a).map φ e _ = _ at k
    rw [k,hf,hf]
    exact (map_residue φ _ _ (by rw [← b.naturality,e]) _ _
      (congrFun (by show Lat.scale i w.val = Lat.mapVec _ (Lat.scale i v.val)
                    rw [Lat.mapVec_scale,hw]))).symm)
  exact ⟨g,fun _ _ x v => (hg x _).trans (hf x v)⟩

def slide (h : Lands i a b) : film a ⟶ film b := h.exists_slide.choose

lemma slide_residue {x : X A} {L M : Lat p n A}
    (hx : L.pt = a.app x) (hy : M.pt = b.app x)
    (v : L.sub) (w : M.sub) (e : w.val = Lat.scale i v.val) :
    h.slide.app x (residue hx v) = residue hy w := by
  obtain rfl := lattice_eq hx
  obtain rfl := lattice_eq hy
  obtain rfl : w = ⟨_,h A x _ v.2⟩ := Subtype.ext e
  exact h.exists_slide.choose_spec _ x v

end Lands
end lat
end OAI.NumberTheory.Langlands.LatticeModifications
