module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.DeckPass
public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.FlatCycles
import OAI.NumberTheory.Langlands.AG.Cy.Fund
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush
import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Effectivity in the deck recipe
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

private lemma from_origin {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [Good (pt k)] [FlatCyclesAPI k] [ChowModelAPI k] [ChartedAPI k]
    {X Y : Space k} {f : X ⟶ Y} {n : ℕ} (a : Origin p f n) :
    ∃ z : Cy X, BM.push f (Cy.classMap _ z) = fundamental Y ∧
      z ∈ Cy.graded X n ∧ 0 ≤ z := by
  have := a.qp
  have := a.perf.qcSepScheme
  have h := a.pe.bequiv.proper
  have := a.flat.rep.source
  have := h.rep.source
  have i := a.pe.isHomeomorph
  have m : Cy.fund Y ∈ (Cy.supported Set.univ).map (Cy.push f) := by
    rw [Cy.push_supported_eq h i.injective, Set.image_univ, i.surjective.range_eq]
    exact Cy.supported_univ
  obtain ⟨z,-,eq⟩ := m
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [← Cy.classMap_push h, eq, Cy.classMap_fund]
  · rw [← Cy.push_graded_iff h i.injective, eq]
    exact Cy.fund_graded a.flat
  · rw [← Cy.push_nonneg_iff h i.injective, eq]
    exact Cy.fund_nonneg a.flat

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]
  [FlatCyclesAPI R.k] [ChowModelAPI R.k] [EtaleModelAPI R.k]
  [QPFlatAPI R.k] [ChartDimAPI R.k] [ChartNormalization R.k]
  [ChartPullFlat R.k] [ECyAPI R.k]
  {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type} [Fintype σ]
  {Y : Deck O σ} {d : ℕ}

lemma Pass.flow_effective (p : Pass Y d) {θ : ECy Y.space (O.fdim d + 1)} (h : Y.Flow θ) :
    θ.Effective := by
  have f := p.firm
  have v := p.via
  have hs : IsOpen Y.generic := by
    rw [f.generic]
    exact (Y.timeSec.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl
  let i := (Y.space.onSet Y.generic).ι
  have hi : OpenImm i := openImm_onSet hs
  obtain ⟨U,u,hu,sur⟩ := (f.charted.openImm hi).atlas
  have hc := hu.comp hi.etale
  have e : Set.range (ptMap (u ≫ i)) = Y.generic := by
    change Set.range (fun x => ptMap (u ≫ i) x) = _
    simp_rw [ptMap_comp]
    rw [← Function.comp_def, Set.range_comp, sur.range_eq, Set.image_univ, range_ptMap_onSet]
  have dr : DenseRange (ptMap (u ≫ i)) := by rw [DenseRange, e]; exact f.dense
  refine ECy.Effective.of_eval f.charted p.dim hc
    (hu.charted.hits_dense f.charted dr p.dim) ?_
  intro x hx
  have := v.origin.perf.good
  have := hu.good
  obtain ⟨z,hz,hg,hn⟩ := from_origin v.origin
  rw [v.dim_eq] at hg
  have b := (hu.domain.bsmooth v.origin.perf (v.charts _ hc e.le).etale).flat
  rw [(v.formula _ hz θ).mp h _ hc e.le, etPull_flat, ← Cy.classMap_pull,
    topCoeff_class hu.domain (hc.dimLE f.charted p.dim) x hx (by simpa using Cy.pull_graded b hg)]
  exact Cy.pull_nonneg b hn x

lemma Pass.wet_effective [ECyEulerAPI R.k] (p : Pass Y d)
    (s : Y.special.gd.Pixel) {z : ECy s.space (O.fdim d)} (h : Y.Wet s z) : z.Effective := by
  obtain ⟨θ,hθ⟩ := p.flow.exists
  have f := p.firm
  have e : (Y.fall θ (O.fdim d)).Effective :=
    (p.flow_effective hθ).cap_eulerAt f.charted f.sp p.dim p.sp f.closed
      (QC.unit_isLine _) Y.timeSec f.range.ge
  obtain ⟨c,-,i,-⟩ := p.pixel s
  rw [← ECy.part_push f.sp c i p.sp z, (p.clip θ hθ s z).mp h]
  exact (e.clip f.sp p.sp s.set).part f.sp c i p.sp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
