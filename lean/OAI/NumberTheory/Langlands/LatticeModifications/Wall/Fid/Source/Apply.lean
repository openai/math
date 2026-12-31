module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Factor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Ambient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Spec
public import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis
public import OAI.NumberTheory.Langlands.AG.Functor
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Applying normalization with a payload presentation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

section

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Ground.Basis R.toGround] [FlatBasic R.k] [ChartedAPI R.k]
  [ChowModelAPI R.k] [QPFlatAPI R.k]

omit [ChartedAPI R.k] [ChowModelAPI R.k] in
lemma meadow {X : Space R.k} {ι : Type} [Fintype ι]
    {i : X ⟶ R.meadow ι} (hi : OpenImm i) :
    Factor R.p i (R.meadowFlat ι) (Fintype.card ι) (R.chartOp ι i) where
  chart := hi
  perfect := R.meadowFlat_perfect _
  flat := (Ground.Basis.ordinary _).flat
  pqp := PerfectQP.of_iso (asIso (R.meadowPerf _))
    (((QPFlatAPI.flat_pt _ _).mp (Ground.Basis.ordinary _).flat).1.perfection _)
  normalized _ := by rw [Ground.chartOp, Ground.meadowOp_eq]; rfl

def MatrixFactor (S : Shape R) : Prop :=
  ∀ (l : ℕ) [NeZero l], Factor R.p (entryChart S l) (R.meadowFlat _)
    (Fintype.card (S.Full l)) (S.atlasOp l)

lemma coordinates (mf : MatrixFactor S) (O : Layer S) [NeZero O.level] {P : Payload R.k}
    {Q : Space R.k} {g : P.space ⟶ Q}
    (hp : Factor R.p (𝟙 _) g P.dim P.op) :
    Factor R.p (chart S O.level P.space) (model S O.level g) (dim S O.level P.dim)
      (boxOp (prod.isPullback ..) O.totalWaterOp P.op) := by
  have ht := meadow (R := R) (OpenImm.of_isIso R.lineMeadow.hom)
  rw [Fintype.card_unit] at ht
  exact (ht.prod (mf _) (prod.isPullback ..)).prod hp (prod.isPullback ..)

end

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {p : ℕ} [FlatBasic k]

lemma Factor.origin [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [ChartedAPI k] [ChowModelAPI k] [QPFlatAPI k] [Good (pt k)]
    {X A B : Space k} {i : X ⟶ A} {g : A ⟶ B} {d} {α : AbsOp X}
    (h : Factor p i g d α) : Origin p g d where
  perf := h.pqp
  pe := h.perfect
  flat := h.flat
  qp := ((QPFlatAPI.flat_pt _ _).mp h.flat).1
  fundamental := by
    have := h.flat.rep.source
    exact (h.equiv.bijective (.id_horiz _)).existsUnique _

lemma presented {P : Payload k} {Q : Space k} {g : P.space ⟶ Q}
    (h : PerfectQP P.space) (pe : PerfectEquiv p g)
    (flat : BFlat (toPt Q) P.dim)
    (e : ∀ hg : BEquiv g, P.op = (flatOp _).chain hg.op) :
    Factor p (𝟙 _) g P.dim P.op where
  chart := OpenImm.of_isIso _
  pqp := h
  perfect := pe
  flat := flat
  normalized hg := by
    rw [← e hg, flatOp_id]
    exact (P.op.thenAs_unit (hg.proper.rep.comp flat.rep)).symm

lemma bare [Fact p.Prime] [CharP k p] [PerfectRing k p] [ChartedAPI k] :
    Factor p (𝟙 _) (𝟙 _) (Payload.bare k).dim (Payload.bare k).op := by
  refine presented (P := Payload.bare k) (PerfectQP.pt p)
    (.of_isIso p _) (BSmooth.iso (𝟙 (pt k))).flat ?_
  intro hg
  change Op.unit _ = (flatOp (𝟙 (pt k))).chain (Op.unit _)
  rw [flatOp_id]
  exact ((Op.unit _).thenAs_unit (BRep.id _)).symm

end

section

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {C : Cadastre S} {D : Setting R} {r : Reading D O} {ν : D.Trace} {z : M.Crop}
  {P : Payload R.k} {W : M.Skiff P}

lemma ratios [RowsAPI R.k] (h : Calibrated C r ν W z) : OrderRatio z where
  exists_eq i d := by
    obtain ⟨x,e,hx⟩ := h.top i
    rw [h.dim] at hx
    have f := h.valid.fertile
    obtain ⟨n,m,s,hn,hs,hi,hv⟩ := (f.root hx).ratio f.chart f.normal f.good.dense d
    rw [map_sub] at hv
    exact ⟨n,m,hn,s,hs,e ▸ hi,sub_eq_zero.mp hv⟩
  reads i d n m s hs hi he := by
    rw [Parameter.Touch.eval_of]
    apply Parameter.Touch.val_ratio _ hs hi
    rw [map_sub, he, sub_self]

private lemma generic (h : Calibrated C r ν W z) {U : Space R.k} (u : U ⟶ M.space) :
    Set.range (ptMap (u ≫ W.base)) ⊆ O.generic ↔
    Set.range (ptMap u) ⊆ M.param.sec.zeroSetᶜ := by
  rw [Set.range_subset_iff, Set.range_subset_iff]
  have e : M.param.sec.zeroSetᶜ = ptMap M.t ⁻¹' R.generic := by
    rw [Ground.generic_eq,Set.preimage_compl,← QC.Sec.zeroSet_pull]
    rfl
  rw [e, ← h.valid.param]
  exact forall_congr' fun x => by cases x; rfl

variable [Ground.Basis R.toGround] [FlatBasic R.k] [ChartedAPI R.k]
  [ChowModelAPI R.k] [QPFlatAPI R.k] [EtaleModelAPI R.k]
  [ChartPullFlat R.k]

lemma apply (mf : MatrixFactor S) {Q : Space R.k} {g : P.space ⟶ Q}
    (hp : Factor R.p (𝟙 _) g P.dim P.op) (h : Calibrated C r ν W z) :
    Via W g := by
  have : NeZero O.level := ⟨h.valid.high.ne'⟩
  have f := coordinates mf O hp
  have ht := f.flat.rep.source
  have hg := f.equiv
  have ha := hg.proper.rep.source
  exact {
    chart := f.chart
    origin := f.origin
    charts := by
      intro U u hu gen
      have hv := h.coords hu ((generic h u).mpr gen)
      rw [coords, ← Category.assoc]
      exact ⟨hu.domain, ChartedAPI.etale_comp hv.etale f.chart.etale⟩
    dim_eq := by
      have := S.overhead_dim O.level
      unfold dim Layer.fdim
      omega
    formula := by
      intro c hc θ
      constructor
      · intro orient U u hu gen
        have gen' := (generic h u).mpr gen
        have hv := h.coords hu gen'
        rw [orient hu gen', etPull_flat, coords, ← Category.assoc]
        exact f.formula hc (hu.domain.bsmooth (f.pqp.openImm f.chart) hv.etale).flat
      · intro hh _ U u hu gen
        have hv := h.coords hu gen
        rw [hh u hu ((generic h u).mp gen), etPull_flat, coords, ← Category.assoc]
        exact (f.formula hc (hu.domain.bsmooth (f.pqp.openImm f.chart) hv.etale).flat).symm
  }

omit [Ground.Basis R.toGround] in
lemma apply_horizontal [ChartChowAPI R.k] (mf : MatrixFactor S) [PierAPI R] {l : ℕ} [NeZero l]
    {Q : Space R.k} {g : P.space ⟶ Q} {Y : P.Pier S l}
    (hp : Factor R.p (𝟙 _) g P.dim P.op) (vp : P.Valid) (hy : Y.Valid) :
    ViaPier Y g := by
  have f := (mf l).prod hp hy.rect
  have fy := hy.facts vp
  have ha := f.flat.rep.source
  have hb := f.equiv.proper.rep.source
  have := fy.pqp.good
  exact {
    chart := f.chart
    origin := f.origin
    dim_eq := by
      have := S.overhead_dim l
      omega
    charts _ hu := ⟨hu.domain, ChartedAPI.etale_comp hu.etale f.chart.etale⟩
    formula := by
      intro c hc U u hu
      have b := (hu.domain.bsmooth fy.pqp hu.etale).flat
      rw [← ECy.etPull_eval_id fy.pqp hu, fy.eval hy.rect, etPull_flat, etPull_flat,
        ← Op.thenAs_eval (k := toPt U) _ _ (Subsingleton.elim ..) b.rep]
      exact f.formula hc b
  }

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
