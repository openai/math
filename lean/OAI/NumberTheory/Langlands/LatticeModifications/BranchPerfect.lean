module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.Pullback
public import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Branch perfection and membership via witnesses -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
    {σ : Equiv.Perm E} {w : List (Step n E)} {t l : ℕ∞}

instance atlas_zariski : Zariski (uAtlas p k σ w l) :=
  .of_isPullback (returnLeg.isPullback_drop ..)

instance : Zariski (uBranch p k σ w t l) :=
  zariski_saturated (locus ..) (perfectGen_saturated ..)

variable [Finite E]

instance atlas_perfectLocal : PerfectLocal p (uAtlas p k σ w l) :=
  (returnLeg.isPullback_drop ..).perfectLocal p

instance atlas_perfect : IsPerfect p (uAtlas p k σ w l) := PerfectLocal.isPerfect p

instance : PerfectLocal p (uBranch p k σ w t l) :=
  Subsp.perfectLocal p (locus ..) (fun _ => perfectGen_back _)

instance : IsPerfect p (uBranch p k σ w t l) := PerfectLocal.isPerfect p


lemma witness_map_iff (d : dataSpace p k σ w t l A)
    (x b : ghostGauge p k n E A) (φ : A ⟶ B) :
    Witness ((dataSpace ..).map φ d) ((ghostGauge ..).map φ x) ((ghostGauge ..).map φ b) ↔
    (isoJet ..).map φ d.1.clutch = (isoJet ..).map φ (isoJet.ofGauge l d.1.base b) ∧
    (isoJet ..).map φ d.2.2 = (isoJet ..).map φ (isoJet.ofGauge t (latSpace.std p n E A) x⁻¹) ∧
    (isoJet ..).map φ d.2.2 = (isoJet ..).map φ (isoJet.ofGauge t (latSpace.std p n E A)
       (fx σ x * b)⁻¹) ∧
    (chain ..).map φ d.2.1.val = (chain ..).map φ ((chain.ghostAc ..).act (fx σ x) d.1.path) ∧
    (latSpace ..).map φ d.2.1.val.tgt = (latSpace ..).map φ
      ((latSpace.ghostAc ..).act x d.1.base) := by
  simp only [isoJet.map_ofGauge, latSpace.map_std, Gr.base_inv, Gr.base_mul, fx,
    Gr.Ac.natural, ← chain.map_tgt, ← Hom.naturality]
  constructor
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩


private def witnesses : Subsp
    (dataSpace p k σ w t l ×ₛ ghostGauge p k n E ×ₛ ghostGauge p k n E) where
  mem d := Witness d.1 d.2.1 d.2.2
  map φ _ h := Witness.map h φ

private lemma witnesses_perfect : PerfectLocal p
    (witnesses (σ := σ) (p := p) (k := k) (w := w) (t := t) (l := l)).space := by
  refine Subsp.perfectLocal p _ ?_
  intro A d h
  obtain ⟨g,h,j,k,l⟩ := (witness_map_iff d.1 d.2.1 d.2.2 _).mp h
  exact ((PerfectLocal.back_eq p g).and ((PerfectLocal.back_eq p h).and
    ((PerfectLocal.back_eq p j).and ((PerfectLocal.back_eq p k).and
    (PerfectLocal.back_eq p l))))).mono fun _ => (witness_map_iff ..).mpr

lemma Witness.mem {d : dataSpace p k σ w t l A}
    {x b : ghostGauge p k n E A} (h : Witness d x b) :
    (locus ..).mem d := by
  refine perfectGen_saturated _ _
    ((witnesses_perfect.zarEquiv.surj ⟨(d,x,b),h⟩).mono ?_)
  rintro B φ ⟨⟨⟨d',x',b'⟩,h'⟩,e⟩
  have : (dataSpace ..).map (core.proj p B) d' = (dataSpace ..).map φ d :=
    congrArg (fun q => q.val.1) e
  rw [← this]
  exact (perfectGen ..).map _ (Witness.mem_perfect h')

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
