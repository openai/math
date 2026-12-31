module

public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Flag
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Fibers

/-!
# Geometry of a Palace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]
open Space

variable [AmpleAPI] {X Y : Space k} {d r : ℕ}

lemma Court.pt (k : Type) [CommRing k] : Court (Space.pt k) 0 := by
  have h := (OpenImm.of_isIso (𝟙 (Space.pt k))).etale
  have p : ProjMap (toPt (Space.pt k)) := ProjMap.of_isIso (𝟙 _)
  exact ⟨h.smooth, h.fibersPureDim, p, p.qp⟩

lemma Court.step (base : Court Y d) {f : X ⟶ Y}
    (s : Smooth f) (p : ProjMap f) (dim : FibersPureDim f r) : Court X (d+r) := by
  rw [Nat.add_comm]
  have hp : ProjMap (toPt X) := p.comp base.projective
  exact ⟨s.comp base.smooth, dim.comp base.fibers
    (p.finiteType.locallyFiniteType.locallyFiniteExpansion)
    (base.projective.finiteType.locallyFiniteType.locallyFiniteExpansion)
    s.flat, hp, hp.qp⟩

lemma Court.iso (e : X ≅ Y) (h : Court Y d) : Court X d :=
  let ht := (OpenImm.of_isIso e.hom).etale
  h.step ht.smooth (.of_isIso _) ht.fibersPureDim

variable [Grass.API]

lemma Palace.court {S} (h : Palace X d S) : Court X d := by
  induction h with
  | start => exact Court.pt _
  | step M rk _ _ _ ih =>
    exact ih.step (Grass.smooth_π rk.isBundle 1) (Grass.projMap (fun _ x => (rk.isBundle x).finite) 1)
      (by simpa using Grass.fibersPureDim_π rk 1)
  | iso e _ ih => exact Court.iso e ih

theorem CourtAPI.make : CourtAPI where
  court := Palace.court
  velvet := velvet_palace
  cast P a _ _ := cast_palace P a (velvet_palace a _)

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
