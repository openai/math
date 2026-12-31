module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
public import OAI.NumberTheory.Langlands.AG.StageHeight
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo
import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
import OAI.NumberTheory.Langlands.LatticeModifications.RelCoord
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QuasiCompact
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.SpaceBase

/-! # Raising through the path tower -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits

open Langlands
open Langlands.AG Space uAtlas

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {X Y Z T U : Space k} {d e : ℕ}

@[expose] def Riser (f : X ⟶ Y) (e : ℕ) : Prop :=
  ∀ ⦃T U : Space k⦄ {a : T ⟶ X} {b : T ⟶ U} {c : U ⟶ Y} {d : ℕ} [IsPerfect p U],
    IsPullback a b f c → StageHeight U d → IsPerfect p T ∧ StageHeight T (d+e)

lemma Riser.iso (f : X ⟶ Y) [IsIso f] : Riser p f 0 := by
  intro T U a b c d _ sq h
  have := sq.isIso_snd_of_isIso
  exact ⟨(OpenImm.of_isIso b).isPerfect p, h.iso (asIso b).symm⟩

section
variable {p} {f : X ⟶ Y}

lemma Riser.base (r : Riser p f d) {a : T ⟶ X} {b : T ⟶ U} {c : U ⟶ Y}
    (sq : IsPullback a b f c) : Riser p b d := by
  intro _ _ _ _ _ _ _ sq' h
  exact r (sq'.paste_horiz sq) h

lemma Riser.comp {g : Y ⟶ Z} (r : Riser p f e) (s : Riser p g d) :
    Riser p (f ≫ g) (d+e) := by
  intro T U a b c n _ sq h
  have sg := pb.isPullback g c
  have sf := pb.isPullback f (pb.fst g c)
  obtain ⟨_,hg⟩ := s sg h
  obtain ⟨_,hf⟩ := r sf hg
  let i := sq.isoIsPullback _ _ (sf.paste_vert sg)
  rw [← add_assoc]
  exact ⟨(OpenImm.of_isIso i.hom).isPerfect p, hf.iso i.symm⟩
end

lemma Riser.ofSmooth {f : X ⟶ Y} (hf : Smooth f) (hq : QuasiCompact f)
    (he : FibersPureDim f e) (surj : Function.Surjective (ptMap f)) :
    Riser p (f.perfection p) e := by
  intro T U a b c d _ sq h
  let g := c ≫ perfection.proj p Y
  have sf := pb.isPullback f g
  have n : Nonempty (pb f g).Pt := by
    obtain ⟨x,ex⟩ := surj (ptMap g h.alive.some)
    obtain ⟨t,_⟩ := sf.exists_pt x _ ex
    exact ⟨t⟩
  have hy := (h.over (hf.base sf) (hq.base sf) (he.base sf) n).perfection p
  have pg : g.perfection p = perfection.proj p U ≫ c := by
    apply perfection.hom_ext
    rw [Hom.perfection_proj,Category.assoc]
  have sq' : IsPullback ((pb.fst f g).perfection p)
      ((pb.snd f g).perfection p ≫ perfection.proj p U) (f.perfection p) c :=
    (sf.perfection p).of_iso (Iso.refl _) (Iso.refl _) (asIso (perfection.proj ..))
      (Iso.refl _) (by simp) (by simp) (by simp) (by simpa using pg)
  let i := sq.isoIsPullback _ _ sq'
  exact ⟨(OpenImm.of_isIso i.hom).isPerfect p,hy.iso i.symm⟩

variable (k) {n : ℕ} {E : Type} [Finite E]
local instance : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩

section
variable [Grass.API]

lemma step_riser (s : Step n E) : Riser p (chain.src p k [s]) s.dim := by
  have h := latSpace.hasRank_red p k n s.factor
  have q : (latSpace.red p k n s.factor).IsFinite := fun _ x => (h.isBundle x).finite
  have g := Riser.ofSmooth p (Grass.smooth_π h.isBundle s.grRank)
    (Grass.proper_π q s.grRank).finiteType.quasiCompact
    (Grass.fibersPureDim_π h _) (Grass.surjective_π h s.grRank_le)
  have := chain.panel_iso p k s
  have t := (Riser.iso p (perfection.homLift p (chain.panel p k s))).comp
    (g.comp (.iso p (perfection.proj ..)))
  rwa [Hom.perfection_proj,perfection.homLift_proj_assoc,chain.panel_π,s.dim_gr,
    zero_add,add_zero] at t

lemma path_riser (w : List (Step n E)) : Riser p (chain.src p k w) (w.map Step.dim).sum := by
  induction w with
  | nil => exact .iso p _
  | cons s w ih => exact (ih.base (chain.isPullback p k [s] w).flip).comp (step_riser p k s)


lemma paths_height (w : List (Step n E)) :
    IsPerfect p (paths p k w) ∧ StageHeight (paths p k w) (w.map Step.dim).sum := by
  simpa only [zero_add] using path_riser p k w
    (pb.isPullback _ (latSpace.stdHom ..)) (StageHeight.point k)

end


lemma actor_riser (n : ℕ) (E : Type) [Finite E] (l : ℕ) :
    Riser p (toPt (jetPerf p k n E l)) (jetDim n E l) := by
  have g := (jet.coord_openImm p k n E l).etale
  have h := AffSpace.smooth_π (pt k) (jet.Digits n E 0 l)
  have sm : Smooth (toPt (jet p k n E l)) := g.smooth.comp h
  have fp := (AffSpace.fibersPureDim_π ..).etale
    (LocallyFiniteType.locallyFiniteExpansion h.locallyFinitePresentation.locallyFiniteType) g
  have c : Nat.card (jet.Digits n E 0 l) = jetDim n E l := by
    simpa [jetDim,gaugeDim,mul_comm] using jet.card_digits (n := n) (E := E) 0 l
  rw [c] at fp
  have qc := ((jet.isAffine ..).affine ⟨_,⟨(ptIso k).symm⟩⟩ (toPt (jet p k n E l))).quasiCompact
  have s : Function.Surjective (ptMap (toPt (jet p k n E l))) := by
    intro x
    exact ⟨ptMap (baseConst _ 1) x,by rw [← ptMap_comp]; exact ptMap_id x⟩
  have r := (Riser.ofSmooth p sm qc fp s).comp (.iso p (perfection.proj ..))
  rw [zero_add] at r
  exact r

lemma actor_height (n : ℕ) (E : Type) [Finite E] (l : ℕ) :
    StageHeight (jetPerf p k n E l) (jetDim n E l) := by
  simpa only [zero_add] using
    (actor_riser p k n E l .of_id_fst (StageHeight.point k)).2

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
