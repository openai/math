module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.StageSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.CubeSpark
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkIsBeacon
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiEval

/-! # Effective Betti markings -/

public section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M
open scoped StageEff CubeEff

variable [AnSA]


local macro "BEAC " i:ident ppSpace G:ident ppSpace r:ident ppSpace b:ident ", " t:term : term =>
  `(AXES $i, EDIAG (Cube $i) (Polynomial ℚ) $G, INPUT ($r:ident : ℕ)
    ($b:ident : Beacon $G $r), $t)

private lemma anShell :
    Can (BEAC i G r b, @getE (Shell r ((G.obj Cube.empty).pt qCenter)) _ b.anShell.shell) := by
  eff_intro' i G r (b,hb) n
  rw [Beacon.anShell_face]
  eff_change getE b.openFace at hb
  esa_via fun x : (G.obj Cube.empty).pt qCenter => x.val.support ∉ b.openFace n
  · esa_eff
  · ext
    exact not_not

@[local effect] private lemma exact_center :
    Can (baseExact qCenter) := by
  eff_apply exact_qLine
  esa_eff

@[local effect] private lemma family_region :
    Can (ALL U : Set ℂ, baseFamily (qProbe U)) := by
  eff_intro U
  eff_apply family_qLine _ Subtype.val
  esa_eff

@[local effect] private lemma region :
    Can (ESTAGE S, esa (fun z => z ∈ S.region)) := by
  simp only [Stage.mem_region]
  esa_eff

variable [CellAPI] [FullMapAPI] [BettiCompute]

@[effect] lemma spark :
    Can (BEAC i G r b, INPUT x : (Cube.cell G).HB qCenter ℤ r, semi (b.Spark x)) := by
  eff_intro' i G r b x
  unfold Beacon.Spark
  eff_apply ShellEff.mark i _ (SFT.anFunctor qCenter) G r b.anShell
  · eff
  · eff
  · eff
  · eff
  · eff_apply anShell i G r b
    all_goals eff
  all_goals eff

@[effect] lemma shines :
    Can (BEAC i G r b, ALL (U : Set ℂ) (h : 0 ∈ U),
      INPUT x : (Cube.cell G).probeB (qProbe U) ℤ r, semi (b.Shines h x)) := by
  unfold Beacon.Shines
  esa_eff (full)

variable [StageEff]

omit [BettiCompute] in
@[local effect] private lemma ray :
    Can (ESTAGE S, INPUT y : S.BeamSpace ℤ, getE (S.hereRay y)) := by
  unfold Stage.hereRay Stage.ray
  esa_eff (full)

@[effect] lemma isBeacon :
    Can (ESTAGE S, INPUT v, semi (S.IsBeacon v)) := by
  unfold Stage.IsBeacon
  esa_eff

end OAI.NumberTheory.Transcendence.Effective
