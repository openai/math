module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetOrientation
public import OAI.NumberTheory.Langlands.AG.Op.Calibrated

/-! # Calibration using an auxiliary lattice -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {Y : Space k}

/-- Bundle of jet isomorphisms to `i` from a universal lattice. -/
abbrev jetContext (l : ℕ∞) (i : Y ⟶ latSpace p k n E) :=
  isoBundle l prod.snd (prod.fst ≫ i)

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]

variable (p k n E) in
/-- Calibration by adjoining the universal lattice, pulling back and
applying the bundle orientation, is a graded isomorphism.
`W` is the jetContext (up to isomorphism). -/
class JetCalibration : Prop where
  iso {l : ℕ} (hl : 0 < l)
    {X X' Y P W : Space k} {f : Y ⟶ X} (hf : BRep f)
    {a : X' ⟶ X} {t : X' ⟶ latSpace p k n E}
    (d : IsPullback a t (toPt _) (toPt _))
    {b : P ⟶ Y} {q : P ⟶ X'} (s : IsPullback b q f a) (i : Y ⟶ latSpace p k n E)
    {j : W ⟶ P} {c : W ⟶ isoJet p k n E l}
    (r : IsPullback c j (isoJet.ends ..) (prod.lift (q ≫ t) (b ≫ i)))
    {f' : W ⟶ X'} (e : j ≫ q = f') :
    Op.GradedIso (Op.calibrate s ((isoJet.orient p k n E l).base r) e)
      (-jetDim n E l : ℤ)

variable [JetOrientationLaws p k n E] [JetCalibration p k n E]

lemma jetContext.calibrated {l : ℕ} (hl : 0 < l) (i : Y ⟶ latSpace p k n E) :
    (isoBundle.orient l prod.snd (prod.fst ≫ i)).Calibrated (-jetDim n E l : ℤ) := by
  unfold isoBundle.orient
  refine ⟨(JetOrientationLaws.strong _).base _, ?_⟩
  intro X X' Z P W f hf a t d b q s h c j r f' e
  rw [Op.base_base]
  exact JetCalibration.iso hl hf d s (h ≫ i) (r.paste_horiz (isoBundle.isPullback ..)) e

end OAI.NumberTheory.Langlands.LatticeModifications
