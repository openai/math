module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.HayLaw.Hay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Midstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BreezeOp
public import OAI.NumberTheory.Langlands.AG.ECy.Top

/-!
Meadows, hay and forget course.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
variable (G : Ground)
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [ChartChow G.k] [ChartChowAPI G.k] [G.Basis] [FlatCyclesAPI G.k]

lemma meadow_course [ChartDimAPI G.k] [CourtyardAPI G.k] [FlatAPI G.k]
    (ι : Type) [Fintype ι] :
    Course (G.meadowOp ι) (Fintype.card ι) := by
  have h := G.chart_course (c := 𝟙 (G.meadow ι)) (OpenImm.of_isIso _) ((ptIso _).hom ≫ ofPoint (fun _ => 0))
  rwa [chartOp,flatOp_id,Op.thenAs_unit] at h
  exact (G.chart_strong (OpenImm.of_isIso (𝟙 _))).rep

lemma alfalfa [ChartNormalization G.k] : G.HayLaw where
  hay ι _ X Y a b f sq _ _ hx hy n dx dy x hg pos p hp := by
    cases Subsingleton.elim (toPt X) f
    let := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card] at dy hp
    let β := (G.meadowOp ι).base sq
    have w := G.meadow_wet sq hx
    have hd : HasDim (ptMap b p) n := by
      rw [dx.hasDim_iff]
      have := dx.iDim_le (ptMap b p); have := w.dim p; have := hp.iDim_eq; omega
    obtain ⟨r, hr, wr⟩ := w.drip p (by rw [hp.iDim_eq, hd.iDim_eq])
    obtain ⟨z, hz, rfl⟩ := Cy.classMap_surj hg
    have h := Cy.cut_graded w.degree hz
    rw [sub_neg_eq_add] at h
    rw [← Cy.classMap_cut, topCoeff_class hy dy _ hp h, wr z hz,
      ← topCoeff_class hx dx _ hd hz]
    exact mul_nonneg (pos _ hd) hr.le

end Ground

namespace Shape
variable {R : Roster} (S : Shape R)
variable {m l : ℕ} [NeZero m] [NeZero l]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [ChartChowAPI R.k] [R.Basis] [FlatCyclesAPI R.k]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [FlatAPI R.k] [Good (pt R.k)] [AngleLaw R]

lemma forget_course (h : (m : ℕ∞) ≤ l) :
    Course (S.forgetOp h) (S.overhead l - S.overhead m) := by
  have w := Fintype.card_congr (Equiv.ofBijective _ (S.fullIn_bijective h))
  rw [Fintype.card_sum] at w
  change Fintype.card (S.Full m) + Fintype.card (S.Extra m l) = Fintype.card (S.Full l) at w
  have e : S.overhead l - S.overhead m = (Fintype.card (S.Extra m l) : ℤ) := by
    have := S.overhead_dim l; have := S.overhead_dim m; omega
  let x : S.atlas l (baseAlg R.k) := (1 : S.Matrices _)
  rw [e, show S.forgetOp h = _ from divide_atlas_extra S h x]
  exact (R.meadow_course _).base _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
