module

import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint

public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import OAI.NumberTheory.Langlands.LatticeModifications.GhostJet
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Linear
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset

/-!
# Iso jets at the standard lattice, perfect tests

`isoJet.wjet`: from a full Witt matrix. Same iff truncations agree;
every jet of positive depth from std to std is such.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG _root_.CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {E : Type} {l m : ℕ∞}

section
variable {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]

namespace Lat
lemma sameJet_witt {g h : MatUnit n (WittVector p R)} :
    SameJet l (std p n R) (MatUnit.map (algebraMap _ _) g)
      (MatUnit.map (algebraMap _ _) h) ↔
    MatUnit.map (JetRing.of (l:=l)) g = MatUnit.map JetRing.of h := by
  let G (a : MatUnit n (WittVector p R)) := gaugeJet l _ (gauge_witt_std a)
  let H (a : MatUnit n (WittVector p R)) := MatUnit.aut (MatUnit.map (JetRing.of (l:=l)) a)
  rw [← gaugeJet_eq_iff _ (gauge_witt_std g) _ (gauge_witt_std h),
    ← MatUnit.aut.injective.eq_iff]
  change G g = G h ↔ H g = H h
  let e := stdEquiv p n R
  let L := std p n R
  let b := (L.isBC_jet l).comp (IsBC.equiv e)
  let d := isBC_latEntry (Fin n) (JetRing.of (p:=p) (R:=R) (l:=l))
  let c := b.compare d
  have ce (x) : c (L.jet l (e x)) = JetRing.of ∘ x := b.compare_apply d x
  have ac (a) (x) : c (G a x) = H a (c x) := by
    obtain ⟨x,rfl⟩ := L.jet_surjective l x
    obtain ⟨x,rfl⟩ := e.surjective x
    have t : gaugeEquiv _ (gauge_witt_std a) (e x) = e (MatUnit.aut a x) :=
      Subtype.ext ((gaugeEquiv_val ..).trans (MatUnit.aut_map ..))
    rw [ce]
    unfold G
    rw [gaugeJet_jet,t,ce]
    exact (MatUnit.aut_map ..).symm
  constructor
  · intro t
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨x,rfl⟩ := c.surjective x
    rw [←ac, ←ac,t]
  · intro t
    refine LinearEquiv.ext fun x => c.injective ?_
    rw [ac,ac,t]

end Lat

lemma Lats.gauge_witt_std (g : Gauge n E (WittVector p R)) :
    gauge (Gauge.map (algebraMap _ _) g) (std p n E R) = std p n E R :=
  funext fun _ => Lat.gauge_witt_std _

lemma Lats.sameJet_witt {g h : Gauge n E (WittVector p R)} :
    SameJet l (std p n E R) (Gauge.map (algebraMap _ _) g)
      (Gauge.map (algebraMap _ _) h) ↔
    Gauge.trunc l g = Gauge.trunc l h :=
  ⟨fun e => funext fun i => Lat.sameJet_witt.mp (e i),
    fun e i => Lat.sameJet_witt.mpr (congrFun e i)⟩

end

namespace isoJet
variable {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

def wjet (l : ℕ∞) (g : Gauge n E (WittVector p A)) : isoJet p k n E l A :=
  pt l (Lats.std p n E A) (Gauge.map (algebraMap _ _) g)

variable (g : Gauge n E (WittVector p A))

@[simp] lemma src_wjet : (src ..).app (wjet l g) = latSpace.std p n E A := by
  rw [wjet,src_pt,Lats.pt_std]

@[simp] lemma tgt_wjet : (tgt ..).app (wjet l g) = latSpace.std p n E A := by
  rw [wjet,tgt_pt,Lats.gauge_witt_std,Lats.pt_std]

lemma map_wjet (f : A ⟶ B) : (isoJet ..).map f (wjet l g) =
    wjet l (Gauge.map (WittVector.map f.hom.toRingHom) g) := by
  rw [wjet,map_pt,Lats.map_std,wjet,←Gauge.map_comp_apply,←Gauge.map_comp_apply]
  exact congrArg (fun e => pt _ _ (Gauge.map e g)) (RingHom.ext (Ghost.map_witt _))

lemma lower_wjet (e : m ≤ l) : (lower e).app (wjet l g) = wjet m g :=
  lower_pt ..

variable {g}

lemma wjet_eq {h : Gauge n E (WittVector p A)} :
    wjet l g = wjet l h ↔ Gauge.trunc l g = Gauge.trunc l h := by
  rw [wjet,wjet,pt_eq_iff,and_iff_right rfl,Lats.sameJet_witt]

lemma exists_wjet {j : isoJet p k n E l A} (hl : 0 < l)
    (hs : (src ..).app j = latSpace.std p n E A)
    (ht : (tgt ..).app j = latSpace.std p n E A) :
    ∃ g, wjet l g = j := by
  rw [←Lats.pt_std] at hs ht
  obtain ⟨a,rfl⟩ := exists_pt_of_src hl j hs
  rw [tgt_pt] at ht
  have e : Lats.ofFrame 1 = Lats.ofFrame a := by
    rw [Lats.ofFrame_one,Lats.ofFrame_eq]
    exact Lats.pt_bijective.injective ht.symm
  obtain ⟨g,hg⟩ := (Lats.ofFrame_eq_iff ..).mp e
  rw [one_mul] at hg
  exact hg ▸ ⟨g,rfl⟩

/-- Test equality relative to another gauge. -/
lemma pt_mul_witt_eq {h : Gauge n E (WittVector p A)}
    (w : Gauge n E (Ghost p A)) :
    pt l (Lats.std p n E A) (w * Gauge.map (algebraMap _ _) g) =
      pt l (Lats.std p n E A) (w * Gauge.map (algebraMap _ _) h) ↔
    Gauge.trunc l g = Gauge.trunc l h := by
  rw [pt_eq_iff,and_iff_right rfl,← Lats.sameJet_witt]
  constructor
  · intro e
    simpa using (e.mul (Lats.SameJet.refl _ _ w⁻¹))
  · exact fun e => e.mul (Lats.SameJet.refl _ _ w)

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
