module

import OAI.NumberTheory.Transcendence.Eff.VectorMatrix
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GaugeEnum
public import OAI.NumberTheory.Transcendence.Eff.GLDiagram
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Solution
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCross

/-! # Semidecision of universal gauge laws -/

public section
open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective
open DGaugeVertex GaugeVertex

variable [CellAPI] [AnSA] [FullMapAPI]

local macro "BASED " K:ident ppSpace s:ident ", " t:term : term =>
  `(EFIELD $K, ALL $s:ident : $K →+* ℂ, baseExact (Sp.pt $s) ⟶ₑ $t)

private lemma arrow :
    Can (BASED K s, INPUT (v w : DGaugeVertex s), INPUT f,
      semi (Arrow v.toGaugeVertex w.toGaugeVertex f)) := by
  unfold Arrow arrowMatrix
  eff

@[local effect]
private lemma pairMat :
    Can (BASED K s, INPUT (v w u : DGaugeVertex s), ALL h, INPUT φ,
      getE (pairMatrix v.toGaugeVertex w.toGaugeVertex u.toGaugeVertex h φ)) := by
  eff_intro' K s v w u h φ
  eff_intro i j
  rw [pairMatrix, LinearMap.toMatrix_apply, Basis.tensorProduct_apply,
    LinearMap.comp_apply, TensorProduct.lift.tmul]
  eff

private lemma pair :
    Can (BASED K s, INPUT (v w u : DGaugeVertex s), INPUT f,
      semi (Pair v.toGaugeVertex w.toGaugeVertex u.toGaugeVertex f)) := by
  unfold Pair
  eff

private lemma diag :
    Can (BASED K s, glDiagramData ((gaugeDiagram s).reindex toGaugeVertex)) := by
  eff_intro' K s
  eff_split
  · eff
  eff_split
  · eff_intro v
    eff_change semi False
    eff
  eff_split
  · eff_apply arrow K s
    all_goals eff
  · eff_apply pair
    all_goals eff

theorem GaugeLaw.assemblyStep [BettiCompute] [Cell.HBFinite] (dec : GLDecision.{0,1,1}) : GaugeLaw where
  can := by
    eff_intro' K s α v P
    rw [show (∀ g : Gauge s, P (fun i => (v i).gl g)) ↔
        (∀ x, (gaugeDiagram s).Holds (algebraMap ℚ ℂ) x →
          P (fun i => x (v i).toGaugeVertex)) from by
      simp only [gaugeDiagram_holds_iff, forall_exists_index]
      exact ⟨fun h x g e => e ▸ h g, fun h g => h _ g rfl⟩]
    eff_have : baseExact (Sp.pt s)
    · eff_intro r
      rw [Sp.toRingHom_pt]
      eff_apply AnCore.toExact
      esa_eff
    eff_apply dec ℚ (algebraMap ℚ ℂ) (GaugeVertex s) n
      (gaugeDiagram s) (DGaugeVertex s) toGaugeVertex Simple cover α v P
    · eff
    · eff_intro r
      eff_apply AnCore.fromExact
      eff
    · eff_apply can_enum_simple
      all_goals eff
    · eff_apply diag
      all_goals eff
    all_goals eff

end OAI.NumberTheory.Transcendence.Effective
