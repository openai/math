module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Anchor
public import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundAlgorithm
public import OAI.NumberTheory.Transcendence.MumfordTate.A.QEPIReduce
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FiniteAdelic
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.OracleSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.UnitsDefs

/-! # Rounding on anchors

Here we assemble the matrix period-relations algorithm
by supplying the required hypotheses to the rounding algorithm.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate MumfordTate.Round FiniteGal Deep Groups

/-- Input anchor cell with integral Betti basis and any de Rham basis. -/
scoped macro "ANCHOR " X:ident ppSpace i:ident ppSpace n:ident ppSpace f:ident ", "
    t:term : term =>
  `(ECELL ℚ $X, INPUT $i:ident : ℤ, GLDIM $n,
      INPUT $f:ident : Cell.Frames $X (algebraMap ℚ ℂ) $i $n,
      ALL _ : Cell.IntegralBasis $X _ _ (Cell.Frames.b $f), $t)

class TateKZ : Prop where
  can : Can (kz tatePeriod)

theorem TateKZ.assemblyStep [ESATheory] [KZAPI] (hp : KZ.PiPeriod) : TateKZ where
  can := by
    have hI : Can (kz Complex.I) := by
      eff_apply KZAPI.alg
      esa_eff
    apply (KZAPI.mem _).mpr
    exact mul_mem (mul_mem (ofNat_mem _ _) hp) ((KZAPI.mem _).mp hI)

namespace Anchor

lemma kz_cell [Cell.HBFinite] [Cell.Frames.PeriodBC] [EDRPeriod] :
    Can (EFIELD K, ALL s : K →+* ℂ, (INPUT a, exactC (s a)) ⟶ₑ
      ECELL K X, INPUT i : ℤ, GLDIM n,
        INPUT (f : X.Frames s i n) (a j : n), kz (f.period⁻¹.val a j)) := by
  eff_intro' K s X i n f a j
  rw [f.period_inv_apply]
  eff_apply EDRPeriod.coordinates
  all_goals eff

variable (pp : PP)

lemma etPlus_input [CellOrbitOracle] [FiniteGamma] [GQOrbit] :
    Can (ANCHOR X i n f, ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ getE (Module.finrank ℚ K) ⟶ₑ E.InputData (X.etPlus K f.b)) := by
  eff_intro' X i n f hb K
  eff_split
  · eff_apply rhoData
    · eff
    · eff
    eff_apply FiniteGamma.plus X i n f.b hb
    all_goals eff
  · eff_apply CellOrbitOracle.can K X i n f.b hb
    all_goals eff

lemma can_numeric [ESATheory] [Cell.HBFinite] [Cell.Frames.PeriodBC]
    [EDRPeriod] [TateKZ] (hapx : KZApprox) :
    Can (ANCHOR X i n f, numeric (f.anchor pp)) := by
  unfold KZApprox at hapx
  eff_intro' X i n f hb a b
  have hinv : (f.anchor pp).P⁻¹ = glSum (f.period⁻¹, tateSys.P) := by
    rw [f.anchor_P, ← map_inv]
    exact congrArg glSum (Prod.ext rfl (inv_inv _))
  rw [hinv, glSum_val]
  eff_destruct! a with [a] [a] <;> eff_destruct! b with [b] [b]
  · rw [fromBlocks_apply₁₁]
    eff_apply apx.of_approxC
    eff_apply hapx
    eff_apply kz_cell <;> esa_eff
  · rw [fromBlocks_apply₁₂, Matrix.zero_apply]; esa_eff
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply]; esa_eff
  · rw [fromBlocks_apply₂₂]
    eff_change apx tatePeriod
    eff_apply apx.of_approxC
    eff_apply hapx
    eff_apply TateKZ.can

lemma can_jet [ArtinKit] [Geo.DRComparison] [pp.Basic] [PPDenom pp] :
    Can (ANCHOR X i n f, INPUT r, FIND D, JetDenom (f.anchor pp) r D) := by
  eff_intro' X i n f hb r
  eff_obtain D hD : FIND D : n → ℕ, ∀ j, D j ≠ 0 ∧ pp.IsDenom (f.d j) r (D j)
  · eff_apply can_choose_find n (fun _ => ℕ)
      (fun j d => d ≠ 0 ∧ pp.IsDenom (f.d j) r d)
    · eff
    eff_intro j
    eff_apply PPDenom.find
    all_goals eff
  eff_use ∏ j, D j
  · eff
  · exact f.anchor_jetDenom pp hb D hD

lemma can_denom [ArtinKit] [Geo.DRComparison] [pp.Basic] [PPDenom pp] :
    Can (ANCHOR X i n f, ALL _ : (f.anchor pp).TorsorComparison,
      denomData (f.anchor pp) (.inr ())) := by
  eff_intro' X i n f hb ht r
  eff_obtain D hD : FIND D, JetDenom (f.anchor pp) (r+1) D
  · eff_apply (can_jet pp) X i n f hb <;> eff
  eff_use (D, (r+1).factorial ^ (r+1))
  · eff
  · exact hD.clears ht (f.anchor_tHere pp)

structure RoundFacts : Prop where
  basic : pp.Basic
  denom : PPDenom pp
  comparison {X : Cell (SchFT ℚ)} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]
    (f : X.Frames (algebraMap ℚ ℂ) i n) :
    (f.anchor pp).ComparisonResults
  bounds : Can (ANCHOR X i n f, FIND W, HodgeBounds (f.anchor pp) W)

def RoundSupply : Prop := ∃ p : PP, RoundFacts p

variable [ESATheory] [ArtinKit] [Geo.DRComparison] [Cell.EtActionFacts]
  [Cell.Frames.PeriodBC] [EDRPeriod] [TateKZ]
  [CellOrbitOracle] [FiniteGamma] [GQOrbit] [E.EffectiveOfData]
  [Chevalley] [RatGenMHS] [RegularMu] [HodgeSumMHS] [Eliminate]

lemma oracle (h : RoundFacts pp) (hapx : KZApprox) :
    Can (ANCHOR X i n f, PIOracle (glEntries (f.anchor pp).P)) := by
  have := h.basic
  have := h.denom
  eff_intro' X i n f hb
  eff_obtain W hw : FIND W, HodgeBounds (f.anchor pp) W
  · eff_apply (h.bounds) X i n f hb <;> eff
  eff_apply MumfordTate.Round.can_round _ _ _ _ _
    (f.anchor_prepared pp hb (h.comparison f) hw)
  · eff
  · eff
  · eff
  · eff_have c : E.EffectiveConclusion (X.etPlus ⊥ f.b)
    · eff_apply E.EffectiveOfData.direct
      · eff
      eff_apply etPlus_input X i n f hb
      all_goals first | rw [IntermediateField.finrank_bot]; eff | eff
    eff_apply c eff_body eff_snd eff_snd
  · eff_apply (can_denom pp) X i n f hb (h.comparison f).period <;> eff
  · eff_apply (can_numeric pp hapx) X i n f hb <;> eff

theorem assemblyStepMatrixPI [PIAPI] (hs : RoundSupply) (hapx : KZApprox) :
    MatrixPI := by
  obtain ⟨pp,h⟩ := hs
  constructor
  eff_intro' X i n f hb
  rw [PIOracle]
  eff_apply PIAPI.oracle _ (glEntries (f.anchor pp).P)
  · eff
  · eff_apply (oracle pp h hapx) X i n f hb <;> eff
  · eff
  · eff_intro j
    let k : Bool × (n ⊕ Unit) × (n ⊕ Unit) := (true, .inl j.1, .inl j.2)
    have e : perTuple f j = glEntries (f.anchor pp).P k := by
      rw [f.anchor_P]
      dsimp only [glEntries, k]
      rw [← map_inv]
      rfl
    rw [e]
    eff_apply PIAPI.coord
    · eff
    · unfold k; eff
  · eff

end Anchor
end OAI.NumberTheory.Transcendence.Effective
