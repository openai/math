module

import OAI.NumberTheory.Langlands.AG.AffineDescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
public import OAI.NumberTheory.Langlands.AG.Gr.Arena
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ChowLocalization
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.ProjB.ProjCell
import OAI.NumberTheory.Langlands.AG.Jouanolou
import OAI.NumberTheory.Langlands.AG.Gr.Pilot.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.JetLinear
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.SmoothTest
import OAI.NumberTheory.Langlands.LatticeModifications.View.ViewWindow

/-! # Panorama assembly -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]

variable [Gr.StadiumAPI k] [AmpleAPI] [Grass.API]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  [Good (pt k)] [RatBoundAPI k]
  [QPFlatAPI k] [ChowModelAPI k] [GrassChowAPI k] [ChowPointAPI k] [OpDetectAPI k]
  [JetOrientation p k n E] [JetHomotopy p k n E] [JetAcyclic p k n E]

public lemma panorama
    (cell : ∀ {X Y : Space k} {f : Y ⟶ X} {n}, ProjB.Cell f n → BHomotopy f) :
    Panorama p k n E where
  lift D := D.lift
  rich l hl N := by
    obtain ⟨D⟩ := jet.linearGroup p k n E hl
    obtain ⟨r,hi,_,sm,d,pu⟩ := D.exists_high N
    obtain ⟨_,h,j,q,a,c⟩ := QP.jouanolou r.B
    exact ⟨⟨l,by exact_mod_cast hl,r,d,sm,pu,_,q,a,h,j,c⟩,rfl,hi⟩
  duality D := by
    have := D.qp
    have h := (QPFlatAPI.smooth_pt D.r.B D.d).mpr ⟨inferInstance,D.smooth,D.pure⟩
    have g := (D.cell.bsmooth.comp h).strong
    have e := g.thenAs (PerfectEquiv.proj p D.J).homotopy.toStrong
      (show _ = toPt _ from rfl)
    have := e.rep.source
    exact ⟨inferInstance,_, by simpa [View.m,add_comm] using (pt_duality k).strong e⟩
  view D _ hi _ h := D.window hi (cell D.cell) h
  bij := fun w _ _ hf _ hi  _ _ s => w.bij topGenerates (lattice_TestSmooth p k n E) hf hi s

end OAI.NumberTheory.Langlands.LatticeModifications
