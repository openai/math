module

import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compose
public import OAI.NumberTheory.Langlands.LatticeModifications.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Teich
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
import OAI.NumberTheory.Langlands.LatticeModifications.GhostJet
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws

/-! # Digit edit charts -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}
  {A B : CommAlgCat.{0} k} {l : ℕ}

namespace teich

@[expose] def emitGauge (x : teich p k n E l A) : Gauge n E (WittVector p A) :=
  Teich.gauge p ((perfection.proj p _).app x).property

lemma emitGauge_map (φ : A ⟶ B) (x : teich p k n E l A) :
    emitGauge ((teich ..).map φ x) = Gauge.map (WittVector.map φ.hom.toRingHom) (emitGauge x) :=
  Teich.gauge_map p _ _


private def beadPt [PerfectRing A p] (x : teich p k n E l A) : isoJet p k n E l A :=
  isoJet.pt (l:ℕ∞) (Lats.std p n E _) (Gauge.map (algebraMap _ _) (emitGauge x))

private lemma map_beadPt [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : teich p k n E l A) :
    beadPt ((teich ..).map φ x) = (isoJet ..).map φ (beadPt x) := by
  unfold beadPt
  rw [emitGauge_map, isoJet.map_pt,Lats.map_std]
  refine congrArg (isoJet.pt _ _) (funext fun e => Units.ext ?_)
  ext i j : 1
  exact (Ghost.map_witt φ.hom.toRingHom ((emitGauge x e).val i j)).symm

variable (p k n E l) in
def bead : teich p k n E l ⟶ isoJet p k n E l :=
  PerfectLocal.lift p beadPt map_beadPt

lemma bead_app [PerfectRing A p] (x : teich p k n E l A) :
    (bead p k n E l).app x =
      isoJet.pt _ (Lats.std p n E _) (Gauge.map (algebraMap _ _) (emitGauge x)) :=
  PerfectLocal.lift_app p beadPt map_beadPt x

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)]
lemma bead_src :
    bead p k n E l ≫ isoJet.src .. = toPt _ ≫ latSpace.stdHom .. := by
  refine PerfectLocal.hom_ext p fun _ _ x => ?_
  simp [bead_app]

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)]
lemma bead_tgt :
    bead p k n E l ≫ isoJet.tgt .. = toPt _ ≫ latSpace.stdHom .. := by
  refine PerfectLocal.hom_ext p fun A _ x => ?_
  have h : (Lats.std p n E A).gauge (Gauge.map (algebraMap _ _) (emitGauge x)) = Lats.std p n E _ :=
    funext fun _ => Lat.gauge_witt_std ..
  simp [bead_app,h]

end teich


namespace isoBundle

structure Pen (l : ℕ) {T : Space k} (i o : T ⟶ latSpace p k n E) where
  a : T ⟶ isoJet p k n E l
  b : T ⟶ isoJet p k n E l
  a_src : a ≫ isoJet.src .. = i
  a_tgt : a ≫ isoJet.tgt .. = toPt _ ≫ latSpace.stdHom ..
  b_src : b ≫ isoJet.src .. = toPt _ ≫ latSpace.stdHom ..
  b_tgt : b ≫ isoJet.tgt .. = o

namespace Pen
variable [Finite E] {T : Space k} {i o : T ⟶ latSpace p k n E}
  (P : Pen l i o)

@[expose] def chart : T ×ₛ teich p k n E l ⟶ isoBundle l i o :=
  lift prod.fst
    (isoJet.comp (isoJet.comp (prod.fst ≫ P.a) (prod.snd ≫ teich.bead ..)
        (by simp [P.a_tgt]; rfl))
      (prod.fst ≫ P.b) (by simp [P.b_src]; rfl))
    (by simp [P.a_src])
    (by simp [P.b_tgt])

@[reassoc (attr := simp)] lemma chart_base : P.chart ≫ base .. = prod.fst := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.isoBundle.Pen
