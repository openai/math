module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
Maps into a charted space étale over the base, out of arbitrary presheaves,
are determined by their composites to base and values at geometric points.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open Langlands

open _root_.CategoryTheory Langlands.AG Space

variable {R : Roster} {X Y Z : Space R.k}

@[elab_as_elim]
lemma inductionGeo {P : X.Pt → Prop} (t : X.Pt)
    (next : ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
      (x : X (CommAlgCat.of R.k K)), P (point x ⊥)) : P t := by
  refine Pt.inductionField t ?_
  intro F _ _ x
  let K := AlgebraicClosure F
  let f := CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k F K)
  have : CharP K R.p := charP_of_injective_algebraMap (algebraMap R.k K).injective _
  convert next K (X.map f x) using 1
  rw [point_map]
  congr 1
  exact Subsingleton.elim ..

variable [ChartedAPI R.k] {f : Y ⟶ Z}

private lemma pair_etale {U} {u : U ⟶ Y} (hu : Etale u) (he : Etale (u ≫ f)) :
    Etale (u ≫ diagonal f) := by
  let a := pb.fst (u ≫ f) f
  let b := pb.snd (u ≫ f) f
  let g : U ⟶ pb (u ≫ f) f := pb.lift (𝟙 U) u (Category.id_comp _)
  have hg : Etale g := ChartedAPI.etale_of_comp (g := b) hu (he.pb_snd _)
  let h : _ ⟶ pb f f := pb.lift (a ≫ u) b ((Category.assoc ..).trans (pb.condition _ _))
  have sq : IsPullback a h u (pb.fst f f) := by
    exact .of_bot (pb.isPullback (u ≫ f) f) rfl (pb.isPullback f f)
  change Etale (g ≫ h)
  exact ChartedAPI.etale_comp hg (hu.base sq)

lemma geo_ext {f : Y ⟶ Z}
    (hy : Charted Y) (het : ∀ {U} {u : U ⟶ Y}, PQPChart u → Etale (u ≫ f))
    {g h : X ⟶ Y} (w : g ≫ f = h ≫ f)
    (geo : ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
      (x : X (CommAlgCat.of R.k K)), g.app x = h.app x) : g = h := by
  have := hy.fpqcSheaf
  obtain ⟨U,u,hu,s⟩ := hy.atlas
  let d := u ≫ diagonal f
  let i := pb.lift g h w
  have e := (pair_etale hu.etale (het hu)).pb_snd i
  have ep : FpqcJoint (fun _ : Unit => pb.snd d i) := by
    refine .of_flat_lfp (fun _ => e.smooth.flat) (fun _ => e.smooth.locallyFinitePresentation) ?_
    intro t
    refine ⟨(), ?_⟩
    refine inductionGeo t ?_
    intro K _ _ _ _ x
    obtain ⟨a,m⟩ := s (point (g.app x) ⊥)
    have z : ptMap d a = ptMap i (point x ⊥) := by
      rw [ptMap_comp,m,ptMap_point,ptMap_point]
      congr 1
      exact Subtype.ext (Prod.ext rfl (geo x))
    obtain ⟨t,-,p⟩ := (pb.isPullback ..).exists_pt _ _ z
    exact ⟨t,p⟩
  refine ep.hom_ext (fun _ => ?_)
  ext A x
  exact (congrArg (fun y => y.val.1) x.2).symm.trans (congrArg (fun y => y.val.2) x.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
