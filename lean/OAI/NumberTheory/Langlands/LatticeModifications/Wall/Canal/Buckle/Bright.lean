module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Kin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Penthouse
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# A badge covering all rational badges up to extension and remarking
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open AG AG.Space

variable {R : Roster} (S : Shape R)

private lemma pack_basic (i : R.I) [BasicMarkAPI R.p R.k R.n R.E]
    [PointMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E] :
    ∃ (A : R.Alg) (_ : PerfectRing A R.p) (x : S.atlas ⊤ A),
      (∀ q, point (S.fileSlot x i) q ∈ uAtlas.basic _ _ _ _ _) ∧
      ∀ u : Badge S (baseAlg R.k), ∃ f : A ⟶ baseAlg R.k,
        (S.atlas ⊤).map f x = u.data := by
  let w := (S.profile i).word
  obtain ⟨a, h⟩ := BasicMarkAPI.bound (p := R.p) (k := R.k) R.σ w
  let t := MarkRange.threshold w a
  have r : MarkRange w a t ⊤ := MarkRange.start_iff.mpr le_top
  let pr := uBranch.pieceProject R.p R.k R.σ w a t ⊤
  let f := S.run S.fits_max ≫ S.slot ⊤ i
  have hp : Affine pr := (MarkerAPI.piece_branch r).finiteMap.1
  obtain ⟨A, _, z, hz⟩ := pack R.p ((hp.base (pb.isPullback _ f)).isAffine S.affine_top)
  refine ⟨A, inferInstance, z.1.2, ?_, ?_⟩
  · intro q
    rw [h.basic_eq r]
    refine ⟨point z.1.1 q, ?_⟩
    rw [ptMap_point, z.2]
  · intro u
    obtain ⟨d, e⟩ := (PointMarkerAPI.basic_iff r h (S.fileSlot u.data i) ⊥).mp
      (S.basic_of_markable u.data i ⟨_, u.mark i⟩ ⊥)
    obtain ⟨g, hg⟩ := hz ⟨(d, u.data), e⟩
    exact ⟨g, congrArg (fun z => z.1.2) hg⟩

variable [LocalMarkerAPI R.p R.k R.n R.E] [Subsingleton R.I]

private lemma badge (i : R.I) {A : R.Alg} [PerfectRing A R.p]
    (x : S.atlas ⊤ A) (hx : ∀ q, point (S.fileSlot x i) q ∈ uAtlas.basic _ _ _ _ _) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      Function.Surjective (primeMap φ) ∧
      ∃ v : Badge S B, v.data = (S.atlas ⊤).map φ x := by
  obtain ⟨B, φ, _, -, hs, ⟨m⟩⟩ := LocalMarkerAPI.choose (S.fileSlot x i)
  have all (j) : S.Markable ((S.atlas ⊤).map φ x) j := by
    obtain rfl := Subsingleton.elim i j
    obtain ⟨_, h, -⟩ := S.exists_ticket ((S.atlas ⊤).map φ x) i
      (m.pick (𝟙 _) (by intro p; rw [map_id, point_map]; exact hx _))
      (by rw [m.atlas_pick, map_id]; exact (Hom.naturality ..).symm)
    exact ⟨_, h⟩
  exact ⟨B, inferInstance, φ, hs, ⟨_, _, fun j => (all j).choose_spec⟩, rfl⟩

variable [BasicMarkAPI R.p R.k R.n R.E]
  [PointMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]

lemma bright (i : R.I) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (v : Badge S B),
      ∀ u : Badge S (baseAlg R.k),
      ∃ (K : Type) (_ : Field K) (_ : Algebra R.k K) (_ : PerfectRing K R.p)
        (g : B ⟶ CommAlgCat.of R.k K) (j : R.JAll),
        v.map g = (j • u).map (fromBase _) := by
  obtain ⟨A, _, x, hx, pack⟩ := pack_basic S i
  obtain ⟨B, _, φ, hs, v, hv⟩ := badge S i x hx
  refine ⟨B, inferInstance, v, fun u => ?_⟩
  obtain ⟨t, ht⟩ := pack u
  obtain ⟨K, _, _, _, g, e⟩ := extend R.p hs t
  let q := fromBase (CommAlgCat.of R.k K)
  have same : (v.map g).data = (u.map q).data := by
    rw [Badge.map_data, Badge.map_data, hv, ← Space.map_comp, e, Space.map_comp, ht]
  obtain ⟨j, hj⟩ := Badge.lamp_kin same.symm
  exact ⟨K, inferInstance, inferInstance, inferInstance, g, j,
    by rw [Badge.map_smul]; exact hj.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
