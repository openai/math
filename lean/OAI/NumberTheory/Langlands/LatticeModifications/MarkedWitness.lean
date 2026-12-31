module

public import OAI.NumberTheory.Langlands.LatticeModifications.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFrob
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost

/-! # Witnessing a marker -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}
variable {A B : CommAlgCat.{0} k} {t l : ℕ∞}
namespace uBranch

abbrev fx (σ : Equiv.Perm E) (x : ghostGauge p k n E A) : ghostGauge p k n E A :=
  (ghostGauge.F p k n 1 σ).app x

/-- Explicit marking using lifts of the clutch and the key. -/
structure Witness [Finite E] (d : dataSpace p k σ w t l A)
    (x b : ghostGauge p k n E A) : Prop where
  clutch : d.1.clutch = isoJet.ofGauge l d.1.base b
  key : d.2.2 = isoJet.ofGauge t (latSpace.std p n E A) x⁻¹
  mark : d.2.2 = isoJet.ofGauge t (latSpace.std p n E A) (fx σ x * b)⁻¹
  path : d.2.1.val = (chain.ghostAc ..).act (fx σ x) d.1.path
  endpoint : d.2.1.val.tgt = (latSpace.ghostAc ..).act x d.1.base

variable [Finite E] {d : dataSpace p k σ w t l A} {x b : ghostGauge p k n E A}


lemma Witness.map (h : Witness d x b) (φ : A ⟶ B) :
    Witness ((dataSpace ..).map φ d) ((ghostGauge ..).map φ x) ((ghostGauge ..).map φ b) where
  clutch := by
    simpa only [isoJet.map_ofGauge] using! congrArg ((isoJet ..).map φ) h.clutch
  key := by
    simpa only [isoJet.map_ofGauge, latSpace.map_std, Gr.base_inv] using!
      congrArg ((isoJet ..).map φ) h.key
  mark := by
    simpa only [isoJet.map_ofGauge, latSpace.map_std, Gr.base_inv, Gr.base_mul, fx,
        ← Hom.naturality] using! congrArg ((isoJet ..).map φ) h.mark
  path := by
    simpa only [Gr.Ac.natural, fx, ← Hom.naturality] using! congrArg ((chain ..).map φ) h.path
  endpoint := by
    simpa only [← chain.map_tgt, Gr.Ac.natural] using! congrArg ((latSpace ..).map φ) h.endpoint


omit [Finite E] in
lemma fx_pt [PerfectRing A p] (g : Gauge n E (Ghost p A)) :
    fx σ (ghostGauge.pt (A := A) g) =
      ghostGauge.pt (Gauge.shiftMap σ (Ghost.map (pfrob A p)) g) := by
  rw [fx, ghostGauge.F_pt]
  rfl

lemma exhibited_iff [PerfectRing A p] : exhibited d ↔ ∃ x b, Witness d x b := by
  constructor
  · rintro ⟨L,x,b,c1,c2,c3,c4,c5⟩
    have L0 := d.1.start
    rw [c1, isoJet.src_pt] at L0
    change L.pt = d.1.base at L0
    refine ⟨ghostGauge.pt x, ghostGauge.pt b, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← L0, isoJet.ofGauge_pt]; exact c1
    · rw [← Lats.pt_std, ← map_inv, isoJet.ofGauge_pt]; exact c2
    · rw [fx_pt, ← Lats.pt_std, ← map_mul, ← map_inv, isoJet.ofGauge_pt]; exact c3
    · rw [fx_pt]; exact c4
    · rw [← L0, latSpace.ghost_pt]; exact c5
  · rintro ⟨x,b,h⟩
    obtain ⟨x,rfl⟩ := ghostGauge.pt_bijective.surjective x
    obtain ⟨b,rfl⟩ := ghostGauge.pt_bijective.surjective b
    obtain ⟨L,L0⟩ := Lats.pt_bijective.surjective d.1.base
    rcases h with ⟨c1,c2,c3,c4,c5⟩
    rw [← L0, isoJet.ofGauge_pt] at c1
    rw [← Lats.pt_std, ← map_inv, isoJet.ofGauge_pt] at c2
    rw [fx_pt, ← Lats.pt_std, ← map_mul, ← map_inv, isoJet.ofGauge_pt] at c3
    rw [fx_pt] at c4
    rw [← L0, latSpace.ghost_pt] at c5
    exact ⟨L,x,b,c1,c2,c3,c4,c5⟩

lemma Witness.mem_perfect [PerfectRing A p] (h : Witness d x b) : (locus ..).mem d :=
  perfectGen_mem p exhibited (exhibited_iff.mpr ⟨x,b,h⟩)

lemma locally_witness (h : (locus ..).mem d) :
    ZLocal A fun φ => ∃ x b, Witness ((dataSpace ..).map φ d) x b := by
  unfold locus perfectGen Subsp.saturate at h
  refine ZLocal.mono h ?_
  rintro B φ ⟨C, _, ψ, q, e, g⟩
  obtain ⟨x,b,c⟩ := exhibited_iff.mp g
  rw [← e]; exact ⟨_,_,c.map ψ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
