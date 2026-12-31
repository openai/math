module

public import OAI.NumberTheory.Langlands.LatticeModifications.SextantHorizon
import OAI.NumberTheory.Langlands.LatticeModifications.DownPath.Lower
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv

/-!
# Lowering test at a perfect point
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Polygon
variable [PerfectRing A p] [PerfectRing B p] (b : Polygon w)

abbrev east (x : chain p k w A) :=
  lat.residue (lat.pt_lattice ((b.orbit p k 0).app x))

abbrev west (x : chain p k w A) :=
  lat.residue (lat.pt_lattice ((b.wake p k).app x))

def Lay (x : chain p k w A) (t : (b.dusk p k).obj x → (b.dawn p k).obj x) : Prop :=
  ∀ (i : b.Edge) v, v.val ∈ (b.arcLat x i.castSucc).sub →
    ∃ u, t (b.west x v) = b.east x u ∧ u.val ∈ (b.arcLat x i.succ).sub

lemma arc_map {x : chain p k w A} {y : chain p k w B}
    (φ : A ⟶ B) (hy : (chain p k w).map φ x = y) (v) :
    (b.arcLat x v).map φ.hom.toRingHom = b.arcLat y v := by
  apply lat.lattice_eq
  rw [Lat.pt_map,arcLat,lat.pt_lattice,← (b.orbit p k v).naturality,hy]

lemma arc_mem {x : chain p k w A} {y : chain p k w B}
    (φ : A ⟶ B) (hy : (chain p k w).map φ x = y) (v)
    (w) (hw : w ∈ (b.arcLat x v).sub) :
    Lat.mapVec φ.hom.toRingHom w ∈ (b.arcLat y v).sub := by
  rw [← arc_map b φ hy]
  exact ((b.arcLat x v).baseMap _ ⟨w,hw⟩).2

lemma arc_lift {x : chain p k w A} {y : chain p k w B}
    (φ : A ⟶ B) (hy : (chain p k w).map φ x = y)
    (hs : Function.Surjective φ.hom.toRingHom) (v u) (hu : u ∈ (b.arcLat y v).sub) :
    ∃ w ∈ (b.arcLat x v).sub, Lat.mapVec φ.hom.toRingHom w = u := by
  rw [← arc_map b φ hy] at hu
  obtain ⟨w,e⟩ := ((b.arcLat x v).isBC_baseMap _).surjective_of_ringHom
    (WittVector.map_surjective _ hs) ⟨u,hu⟩
  exact ⟨w,w.2,congrArg Subtype.val e⟩

local notation "z" => (p : WittVector p A)

variable [Finite E]

lemma lower (x : chain p k w A) (hn : ∑ i, b.wt i = n)
    (e : WittVector p A) (he : IsRegular (WittVector.constantCoeff e))
    (t : (b.dusk p k).obj x → (b.dawn p k).obj x)
    (ht : ∀ v, WittVector.constantCoeff e • t v = (b.horizon p k).app x v)
    (i : b.Edge) (u) (hu : u ∈ (b.arcLat x i.castSucc).sub) :
    ∃ r s, t (b.west x r) = b.east x s ∧ z • r.val = z • u + e • s.val ∧
      s.val ∈ (b.arcLat x i.succ).sub := by
  have h (w : (b.arcLat x (Fin.last _)).sub) :
      ∃ v : (lat.lattice ((b.wake p k).app x)).sub, z • v.val = w.val := by
    have hw := w.2
    -- project first
    rcases w with ⟨w,_⟩
    change w ∈ _ at hw
    rw [b.wake_last] at hw
    obtain ⟨v,hv,eq⟩ := hw
    exact ⟨⟨v,hv⟩,eq⟩
  choose r hr using h
  obtain ⟨s,hs,w,hw,ht⟩ := (b.orbit_down x).lower (leg_p ..) e he
    (by rw [hn]; exact Lat.rank _) (lat.isBC_residue (lat.pt_lattice ((b.orbit p k 0).app x)))
    (fun w => t (b.west x (r w)))
    (fun w => (ht _).trans (b.horizon_residue _ _ _ _ (hr w).symm)) i u hu
  exact ⟨_,_,ht,(hr w).trans hw,hs⟩

lemma lay_specialize {x : chain p k w A} {y : chain p k w B}
    (φ : A ⟶ B) (hy : (chain p k w).map φ x = y)
    (hs : Function.Surjective φ.hom.toRingHom) (hn : ∑ i, b.wt i = n)
    (e : A) (he : IsRegular e) (hz : φ.hom.toRingHom e = 0)
    (t : (b.dusk p k).obj x → (b.dawn p k).obj x)
    (t' : (b.dusk p k).obj y → (b.dawn p k).obj y)
    (ht : ∀ v, e • t v = (b.horizon p k).app x v)
    (hm : ∀ v, t' ((b.dusk p k).map φ hy v) = (b.dawn p k).map φ hy (t v)) :
    b.Lay y t' := by
  intro i v hv
  obtain ⟨u,hu,hu'⟩ := b.arc_lift φ hy hs _ _ hv
  let d : WittVector p A := WittVector.teichmuller p e
  have hd : WittVector.constantCoeff d = e := by simp [d]
  have hd' : WittVector.map φ.hom.toRingHom d = 0 := by unfold d; rw [WittVector.map_teichmuller,hz]; simp
  obtain ⟨r,s,ht,hw,hs⟩ := b.lower x hn d (hd.symm ▸ he) t (by rw [hd]; exact ht) i u hu
  have h : Lat.mapVec φ.hom.toRingHom r.val = v.val := by
    have h := congrArg (Lat.mapVec φ.hom.toRingHom) hw
    rw [map_add,map_smulₛₗ,map_smulₛₗ,map_smulₛₗ,map_natCast,hd',zero_smul,add_zero,hu',
      ← Lat.scale_one,← Lat.scale_one] at h
    exact (Lat.scale 1).injective h
  have h' : (b.dusk p k).map φ hy (b.west x r) = b.west y v :=
    lat.map_residue φ _ _ (by rw [← (b.wake p k).naturality,hy]) _ _ (congrFun h.symm)
  refine ⟨⟨_,b.arc_mem φ hy 0 _ s.2⟩,?_,b.arc_mem φ hy _ _ hs⟩
  erw [← h',hm,ht]
  exact lat.map_residue φ _ _ (by rw [← (b.orbit p k _).naturality,hy]) _ _ (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Polygon
