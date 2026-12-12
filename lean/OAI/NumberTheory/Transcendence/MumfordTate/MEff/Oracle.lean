module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.OracleSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.Search
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MeasuredEff
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGm
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOracleDefs

/-! # The cell orbit oracle

We use compression on gauges to get a sandwich on the associated
étale actions. The latter is used in the justification; to run
the orbit procedure we only need the matrices over ℚ and the
complexity bound.
-/

noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate MumfordTate.M Betti Groups Arith.Local Cell

local notation "s" => algebraMap ℚ ℂ

variable [ArtinKit] [Frames.Existence] [EmptyNatural] [EtActionFacts]
variable [EtTate] (K : IntermediateField ℚ ℂ)

omit [EtActionFacts] in
private lemma realize_tate (p : Nat.Primes) (σ : GK K) :
    realize (tateAction K) p σ = (GSys.tate s).T (etGauge s p σ.val) := by
  apply gl1.injective
  apply Units.ext
  rw [GSys.tate_gl1, chi_etGauge_rat, inv_inv, gl1_val, realize_tateAction_val]

variable (v : DGaugeVertex s) (e : TensorExpr)
  (hb : v.X.IntegralBasis _ _ v.b)
include hb

private lemma realize_read (p : Nat.Primes) (σ : GK K) :
    realize (e.eval.comp (v.X.etPlus K v.b)) p σ =
      (readTarget v e).T (etGauge s p σ.val) := by
  rw [readTarget_T, realize_apply, MonoidHom.comp_apply, TensorExpr.map_eval,
    ← realize_apply, realize_etPlus, realize_tate, GSys.tate, RSys.dual_T,
    glDual_glDual, realize_etAction _ .rat .rat hb, DGaugeVertex.gl, etGauge_gl_rat]

private lemma sandwich {S : Setup} (hS : S.Stable)
    {d : ℕ} {A B} (h : MeasCert (readTarget v e) S d A B)
    {ρ} (hρ : S.Accompanies ρ) :
    E.Sandwich (e.eval.comp (v.X.etPlus K v.b))
      (glDual.comp (ρ.comp (GK K).subtype)) A B := by
  intro σ
  refine ⟨gl1 (tateAction K σ) ^ d, fun p => ?_⟩
  rw [realize_read K v e hb, h, hS.tblock_eq,
    hρ p σ.val (etGauge _ p σ.val) (etGauge_gl_rat p σ.val S.b),
    ← realize_tate K, Units.val_pow_eq_pow_val, map_pow,
    realize_apply (glDual.comp _), MonoidHom.comp_apply, map_glDual]
  rfl

omit hb
variable [StiffGeometry] [StageEff] [ProbeEff] [E.MeasuredOracle]
  [E.OracleToolkit]

open scoped StageEff
open Module

private lemma from_hit (hm : MeasuredEff) :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], getE (finrank ℚ K) ⟶ₑ
      INPUT v : DGaugeVertex s,
      ALL _ : v.X.IntegralBasis _ _ v.b,
      INPUT e : TensorExpr,
      ESETUP S,
      ALL (p : Nat.Primes) (_ : S.Weak p) (d : ℕ),
      INPUT A B, ALL _ : MeasCert (readTarget v e) S d A B,
      E.OrbitOracle (e.eval.comp (v.X.etPlus K v.b))) := by
  eff_intro' K v hb e S p hS d A B cert
  eff_obtain bound hbound := ProbeEff.bounds S.U S.F S.T S.base S.P hS.mon_trans hS.valid
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨_, z, _, H, ρ, hc, hl, hρ⟩ := hm hS
  eff_apply E.OracleToolkit.sandwich _ _ _ _ _ A B
    (sandwich K v e hb hS.stable cert hρ)
  · eff
  · eff
  · eff
  · eff
  eff_apply E.MeasuredOracle.can S.T S.F H.core ρ hc hl (GK K) (isOpen_GK K)
    bound (finrank ℚ K) (hbound z) (index_GK K).le
  all_goals eff

public theorem CellOrbitOracle.assemblyStep [MeasSearch] (hm : MeasuredEff) : CellOrbitOracle where
  can := by
    eff_intro' K X i n b hb e
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    eff_have : getE p
    · eff_change getE (2:ℕ); eff
    eff_obtain m h := MeasSearch.can p (DGaugeVertex.pack X i b) e
    · eff
    · eff
    · eff
    eff_apply (from_hit hm) K (DGaugeVertex.pack X i b) hb e m.1.val.obj p
      m.1.property m.2.1 m.2.2.1 m.2.2.2 h
    all_goals eff

end OAI.NumberTheory.Transcendence.Effective
