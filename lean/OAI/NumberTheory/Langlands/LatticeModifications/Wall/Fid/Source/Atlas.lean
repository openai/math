module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Apply
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Landing
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

/-!
# Bare ambient and the unmodified model comparison; normalization for decks
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

section

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]

/-- Normalize Atlas absolute class. -/
structure ViaAtlas (S : Shape R) (l : ℕ) [NeZero l] : Prop where
  chart : OpenImm (entryChart S l)
  dim_eq : (Fintype.card (S.Full l) : ℤ) = S.overhead l + S.dim
  origin : Origin R.p (R.meadowFlat (S.Full l)) (Fintype.card (S.Full l))
  formula (z) (hz : BM.push (R.meadowFlat (S.Full l)) z = fundamental _) :
    (S.atlasOp l).eval (ptClass _) = etPull (entryChart S l) z

variable {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}

/-- Vertical normalization equals horizontal. -/
structure Horizontal (M : Model O T) : Prop where
  charts {U : Space R.k} (u : U ⟶ M.special.space) : PQPChart u →
    PQPChart (u ≫ M.special.base) ∧ PQPChart (u ≫ M.special.base ≫ entryChart S O.level)
  fall (θ : ECy M.space (O.fdim S.dim + 1)) (hθ : M.deck.Flow θ)
    {U : Space R.k} (u : U ⟶ M.special.space) (hu : PQPChart u)
    (z) (hz : BM.push (R.meadowFlat (S.Full O.level)) z = fundamental _) :
    ECy.eval u (M.deck.fall θ (O.fdim S.dim)) = etPull (u ≫ M.special.base ≫ entryChart S O.level) z

open Brooke

section

variable [FlatBasic R.k] [ChartDimAPI R.k]
  [ChowModelAPI R.k] [QPFlatAPI R.k] [ChartPullFlat R.k]

lemma atlas (mf : MatrixFactor S) (l : ℕ) [NeZero l] : ViaAtlas S l where
  chart := (mf _).chart
  dim_eq := by have := S.overhead_dim l; omega
  origin := (mf _).origin
  formula z hz := by
    have := (mf l).flat.rep.source
    have := (mf l).equiv.proper.rep.source
    have := (mf l).chart.bsmooth.flat.rep.source
    have h := (mf l).formula hz (BSmooth.iso (𝟙 (S.atlas l))).flat
    rw [flatOp_id, Op.chain, Op.thenAs_unit _ (.of_good _), Category.id_comp] at h
    rw [etPull_flat]
    exact h
end

variable [Brooke.Sound R] [Brooke.Gauge R] [FlatBasic R.k]
  [ChartDimAPI R.k] [MiniEtaleAPI R.k] [EtaleModelAPI R.k]
  [QPFlatAPI R.k] [ChowPointAPI R.k] [ECyAPI R.k] [ChartPullFlat R.k]

lemma horizontal (a : ViaAtlas S O.level)
    {M : Model O T} (h : M.Valid) (hm : MiniEtale M.map)
    (eq : ∀ θ z : ECy M.space (O.fdim S.dim + 1), M.deck.Flow θ → M.Flows z → θ = z) :
    Horizontal M := by
  let f := M.map ≫ O.forget
  have hf : MiniEtale f := hm.comp (mini h.layer)
  have hp := Bay.strand S O.level
  have hb := Bay.raw S O.level
  have p : IsPullback M.special.base M.spIncl (Brooke.origin ..) f :=
    ((pb.isPullback ..).paste_vert (base_pb O)).flip
  have hv := hf.base h.charted hp.charted hb.charted p.flip
  have hj := h.charted.pb (Brooke.sp_charted h.layer) h.layer.charted M.map O.spIncl

  refine ⟨?_, ?_⟩
  · intro U u hu
    rw [← Category.assoc]
    exact ⟨hv hu,(hv hu).comp a.chart.etale⟩

  intro θ flow
  have e : θ = ECy.pull f (strandWater O) := by
    apply eq _ _ flow
    intro U u hu _
    have := hp.good
    rw [hf.eval_pull hu, ← ECy.etPull_eval_id hp (hf hu), strandWater,
      eval_water hp (strand_degree O), etPull_flat, Layer.rawClass,
      Category.assoc, Op.thenAs_eval _ _ _ (hu.domain.bsmooth hp (hf hu).etale).flat.rep]
    rfl
  have ee : M.deck.fall θ _ = ECy.pull M.special.base (rawWater S O.level) := by
    have ht : ((tick R).base (origin_pb S O.level)).HasDegree
        (O.fdim S.dim + 1 - O.fdim S.dim) := by
      rw [add_sub_cancel_left]
      exact Gauge.tick_degree.base _
    rw [e, ← strand_tick O, hf.pull_cap hv hp.charted hb.charted h.charted hj
      (hb.rep hp.charted _) (Sound.raw_dim ..) ht p, Op.base_base]
    have q : IsPullback (toPt _) M.farm.spIncl R.origin M.farm.t := p.paste_horiz (origin_pb ..)
    change _ = ECy.cap ((tick R).base q) _ _
    rw [Gauge.farm M.farm q]
    rfl
  intro U u hu z hz
  rw [ee, hv.eval_pull hu, ← ECy.etPull_eval_id hb (hv hu), rawWater,
    eval_water hb (Gauge.raw ..), a.formula z hz, ← Category.assoc,
    etPull_comp hu.domain hb a.origin.perf (hv hu).etale a.chart.etale]

end

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} (Y : Deck O σ)

/-- Deck coordinate map to perfected ordinary ambient. -/
def deckCoords : Y.space ⟶ ambient S O.level (R.meadow σ) :=
  Y.vRaw ≫ chart S O.level _

theorem deck_coords {A : R.Alg} (x : Y.space A) :
    let v := O.base.app (Y.map.app x)
    (deckCoords Y ≫ model S O.level (R.meadowFlat σ)).app x =
      ((((), fun _ => Y.timeSec.eval x),
        ((), fun i => core.proj R.p A ((entryChart S O.level).app v i))),
       ((), fun i => core.proj R.p A (Y.vec.app x i))) := by
  intro v
  change (((R.meadowFlat Unit).app (fun _ => Y.t.app x),
          (R.meadowFlat _).app ((entryChart S _).app v)), (R.meadowFlat σ).app (Y.vec.app x)) = _
  erw [Ground.meadowFlat_app, Ground.meadowFlat_app, Ground.meadowFlat_app]
  rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [NeZero O.level] [Fintype σ]

section

variable [Ground.Basis R.toGround] [FlatBasic R.k] [ChartedAPI R.k]
  [ChowModelAPI R.k] [QPFlatAPI R.k]

lemma deck_factor (mf : MatrixFactor S) :
    Factor R.p (chart S O.level (R.meadow σ)) (model S O.level (R.meadowFlat σ))
      (dim S O.level (Fintype.card σ)) (Deck.deckOp S O.level σ) := by
  have ht := meadow (R := R) (OpenImm.of_isIso R.lineMeadow.hom)
  rw [Fintype.card_unit] at ht
  have hs := meadow (R := R) (OpenImm.of_isIso (𝟙 (R.meadow σ)))
  have e : R.chartOp σ (𝟙 _) = R.meadowOp σ := by
    rw [Ground.chartOp, flatOp_id]
    exact (R.meadowOp σ).thenAs_unit (hs.equiv.proper.rep.comp hs.flat.rep)
  rw [e] at hs
  exact (ht.prod (mf _) (prod.isPullback ..)).prod hs (prod.isPullback ..)

end

variable [ChartChow R.k] [Good (pt R.k)]

/-- Normalize flow by ordinary fundamental class. -/
structure ViaDeck (n : ℤ) : Prop where
  chart : OpenImm (chart S O.level (R.meadow σ))
  charts {U : Space R.k} (u : U ⟶ Y.space) :
    PQPChart u → Set.range (ptMap u) ⊆ Y.generic → PQPChart (u ≫ deckCoords Y)
  dim_eq : (dim S O.level (Fintype.card σ) : ℤ) = n + 1
  origin : Origin R.p (model S O.level (R.meadowFlat σ)) (dim S O.level (Fintype.card σ))
  formula (z) (hz : BM.push (model S O.level (R.meadowFlat σ)) z = fundamental _)
    (θ : ECy Y.space (n + 1)) :
    Y.Flow θ ↔
    ∀ {U : Space R.k} (u : U ⟶ Y.space),
      PQPChart u → Set.range (ptMap u) ⊆ Y.generic →
      ECy.eval u θ = etPull (u ≫ deckCoords Y) z

variable [Ground.Basis R.toGround] [FlatBasic R.k] [ChartedAPI R.k]
  [ChowModelAPI R.k] [QPFlatAPI R.k] [EtaleModelAPI R.k]
  [ChartPullFlat R.k]

lemma apply_deck (mf : MatrixFactor S)
    (he : ∀ {U : Space R.k} (u : U ⟶ Y.space),
      PQPChart u → Set.range (ptMap u) ⊆ Y.generic → Etale (u ≫ Y.vRaw))
    {n : ℤ} (hn : (dim S O.level (Fintype.card σ) : ℤ) = n + 1) :
    ViaDeck Y n := by
  have f := deck_factor (O := O) (σ := σ) mf
  have := f.flat.rep.source
  have := f.equiv.proper.rep.source
  exact {
    chart := f.chart
    charts := by
      intro U u hu gen
      rw [deckCoords, ← Category.assoc]
      exact ⟨hu.domain, ChartedAPI.etale_comp (he _ hu gen) f.chart.etale⟩
    dim_eq := hn
    origin := f.origin
    formula z hz _ := by
      unfold Deck.Flow
      apply forall_congr'; intro U
      apply forall_congr'; intro u
      apply forall_congr'; intro hu
      apply forall_congr'; intro gen
      rw [etPull_flat, deckCoords, ← Category.assoc,
        f.formula hz (hu.domain.bsmooth (f.pqp.openImm f.chart) (he _ hu gen)).flat]
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
