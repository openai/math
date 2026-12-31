module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Gala.Gala
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Fleece

/-! # Codex costs for Radium -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open MvPolynomial

variable {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E] [TileOrientationLaws R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [TrimOrientLaws R] [FruitLaw R]
  {B : S.Batan}

open Classical in
lemma Gala.read (m : c.Gala B) (hh : c.Harbor) (p e) :
    c.harvest B (c.tensor p e) =
      if e = c.profile.dim then (c.readTint p : ℝ) else 0 := by
  rw [m.readout hh,c.fair_integral]
  split
  · rfl
  · simp [Op.eval]

variable [Grass.API] [Mosaic.LoomFrillLaw R.p R.k R.n R.E]
  [WeftSelfPair R.p R.k R.n R.E] [CycleAPI R.k]

lemma Riding.warp {P : c.Codex} [NoAux S] (J : Riding P)
    (m : c.Gala B) (hc : c.Seamless) :
    c.ermine.Warp c.a.dim (P.form B) c.a.selfScalar := by
  let := c.bare
  have d : c.tileDim = c.a.dim := by rw [tileDim,Fintype.sum_empty,add_zero]
  refine ⟨c.dim,c.ermine_homog,d ▸ J.tips B,c.harvest B,
    fun ls h => J.lead B ls (h.trans d.symm),?_⟩
  have e : c.tensor (c.a.normal X 0) c.profile.dim = c.ermine.normal X 0 := by
    rw [tensor,Fintype.prod_empty,mul_one,c.ermine_normal,
      ← AlgHom.coe_toRingHom,c.a.map_normal]
    simp [Function.comp_def]
  rw [← e,m.read J.harbor,ite_eq_left rfl,hc.standard]

variable [Mosaic.MossLaw R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [Mosaic.DecorateLaw R.p R.k R.n R.E]
  [ChartChow R.k] [ReelBase R] [ReelLegend R]

lemma crown {ℓ₀ : ℕ} {P : c.Codex} (J : Riding P) (m : c.Gala B) (hc : c.Seamless)
    (build : ∀ (T : Trait S) (n : ℕ+), T.Clips n →
      ∃ L : c.Latch T n, ℓ₀ ≤ L.level ∧ L.Tells ∧ L.Bank (1/4) ∧
        Nonempty (L.Gilt P) ∧ L.Glimmer) :
    Nonempty (c.Radium ℓ₀) := by
  choose latch h t b g gl using build
  exact ⟨{
    B := B
    P := P
    tips := J.tips B
    z := c.harvest B
    lead := J.lead B
    read := m.read J.harbor
    warp := J.warp m hc
    witness := hc.witness
    stitch := Witness.stitch
    latch := latch
    height := h
    tells := t
    bank := b
    gilt := g
    glimmer := gl }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
