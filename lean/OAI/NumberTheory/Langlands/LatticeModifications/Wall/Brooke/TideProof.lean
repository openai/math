module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.HayLaw.Hay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.SoundProof
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Water

/-!
# Effectivity after crossing a meadow open

For the entire strand we apply the argument twice, once for line and once for atlas.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

section
variable {R : Roster}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable {X Y Z : Space R.k}

/-- One step: adjoin a meadow open to any space with a graded orientation.
Nonnegativity transport via Hay and flat pull. -/
private lemma meadow_open_cross
    [Sound R] [ChartDimAPI R.k] [ChartTopAPI R.k] [ChartPullFlat R.k]
    [CourtyardAPI R.k] [FlatBasic R.k] [ChowPointAPI R.k]
    [AngleLaw R] [R.toGround.HayLaw]
    {ι : Type} [Fintype ι] {f : Y ⟶ R.meadow ι} (hf : OpenImm f)
    {n m : ℤ} {α : AbsOp X}
    (hx : PerfectQP X) (dx : DimLE X n) (degree : α.HasDegree (-n))
    (pos : ∀ x, HasDim x n → 0 ≤ topCoeff _ x (α.eval (ptClass _)))
    {a : Z ⟶ Y} {b : Z ⟶ X} (s : Rect a b) (en : n + Fintype.card ι = m)
    (z : Z.Pt) (hz : HasDim z m) :
    0 ≤ topCoeff Z z ((boxOp s (R.chartOp ι f) α).eval (ptClass _)) := by
  subst m
  obtain ⟨hm,dm⟩ := field_size R.toGround ι
  let t := prod.isPullback (R.meadow ι) X
  let g := prod.lift (a ≫ f) b
  have e : a ≫ f = g ≫ prod.fst := rfl
  have r := rect_factor t s e rfl
  have hp := hm.prod hx
  have dp := Sound.rect_dim (R := R) t.flip hx.charted hm.charted dx dm
  have hg := hf.base r
  have cz := hp.openImm hg
  let := hp.good
  let := hx.good
  let := hm.good
  let := cz.good
  let := (hm.openImm hf).good
  have w := boxOp_left t s (R.meadowOp ι) α (.of_good _) (.of_good _)
    (flatOp f) (.of_good _) e rfl
  change boxOp s (R.chartOp ι f) _ = _ at w
  rw [w,flatOp_base hf.bsmooth.flat, ← boxOp_flip t _ _ (.of_good _) (.of_good _),
    Op.chain, Op.thenAs_eval _ _ _ (.of_good g), ← etPull_flat,
    boxOp, Op.chain, Op.thenAs_eval _ _ _ (.of_good _)]
  have degm := (AngleLaw.meadow (R := R)).meadow ι
  have grade : α.eval (ptClass _) ∈ grade X n := by
    simpa only [sub_neg_eq_add,zero_add] using degree.eval (pt_duality _).degree
  obtain ⟨_,p,he⟩ := topCoeff_etPull cz hp hg.etale dp z hz
  rw [he _ (by simpa only [sub_neg_eq_add] using (degm.degree.base t).eval grade)]
  apply mul_nonneg p.le
  have eq := (cz.charted.hasDim_etale hp.charted hg.etale z).mpr hz
  exact Ground.HayLaw.hay ι t hx hp dx (by simpa [Nat.card_eq_fintype_card] using dp)
    _ grade pos _ (by simpa [Nat.card_eq_fintype_card] using eq)

theorem tide
    [Sound R] [Gauge R] [ChartDimAPI R.k] [ChartTopAPI R.k] [ChartPullFlat R.k]
    [ChartNormalization R.k] [CourtyardAPI R.k] [FlatBasic R.k] [ChowPointAPI R.k]
    [AngleLaw R] [R.toGround.HayLaw] : Tide R where
  point x h := by
    have d := Sound.point (R := R)
    have bd := (d.iDim_le (basePt R.k)).antisymm (iDim_nonneg _)
    rw [ptClass, ← Cy.classMap_gen,
      topCoeff_class (.pt R.p) d x h (Cy.gen_mem_graded.mpr bd), Cy.gen_apply]
    split <;> norm_num
  raw := by
    intro S l _ P hp Z a b r
    exact meadow_open_cross (R := R) Shape.reed_open.2 hp.pqp hp.dim hp.degree hp.effective r (by
      rw [← S.overhead_dim l,Nat.cast_add]
      omega)
  strand := by
    intro S O _ P hp
    -- T = line × atlas, Z = T × P, X = line × P; Z = atlas × X.
    let s := prod.isPullback R.line (S.atlas O.level)
    let t := prod.isPullback R.line P.space
    let u := prod.isPullback (Strand S O.level) P.space
    let g := prod.lift ((prod.fst (X := Strand S O.level) (Y := P.space)) ≫ prod.fst)
      prod.snd
    have e : prod.fst ≫ prod.fst = g ≫ prod.fst := rfl
    let v := (rect_factor t u e rfl).paste_horiz s.flip
    have h1 := Bay.line (R := R)
    have ha := Bay.raw S O.level
    let := h1.good
    let := hp.pqp.good
    let := ha.good
    let := (h1.prod ha).good
    let := (h1.prod hp.pqp).good
    have eq : boxOp u O.totalWaterOp P.op =
        boxOp v (S.atlasOp O.level) (boxOp t (lineOp R) P.op) := by
      change boxOp u ((lineOp R).chain ((S.atlasOp O.level).base s.flip)) _ = _
      rw [boxOp_left t u _ _ (.of_good _) (.of_good _) _ (.of_good _) e rfl, Op.base_base]
      exact boxOp_flip v _ _ (.of_good _) (.of_good _)
    rw [eq]
    exact meadow_open_cross (R := R) Shape.reed_open.2 (h1.prod hp.pqp)
      (Sound.rect_dim t h1.charted hp.pqp.charted Sound.line_dim hp.dim)
      (box_degree t Gauge.line hp.degree rfl)
      (meadow_open_cross (R := R) (OpenImm.of_isIso R.lineMeadow.hom) hp.pqp hp.dim
        hp.degree hp.effective t (by rw [add_comm]; simp))
      v (by rw [Layer.fdim, ← S.overhead_dim O.level,Nat.cast_add]; omega)

end
end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
