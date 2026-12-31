module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Target
public import OAI.NumberTheory.Langlands.AR.TraceRow
public import OAI.NumberTheory.Langlands.AR.Basic

/-!
# Witness that the kit at one node comes from projection and ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Filter
open scoped Ac

variable {K P : GField} {r : Request K P} {Ω : Type}

/-- A passive ladder, root row, and cuts at that row. -/
structure Foot (K P : GField) (Ω : Type) where
  ladder : AR.Ladder (fun v : FinPlace P => v.toPlace.weight) Ω
  X : (ladder.R 0).C
  pad : StepProfile K.G → Sb ((ladder.R 0).gen X)

abbrev Foot.ar (f : Foot K P Ω) := f.ladder.R 0

variable {I : Type} {C : ℝ} {L : Panel.Law Ω}

/-- Project at each coordinate, then take the ultralimit.
At places without address the visible emit is controlled by the
projections of the specialized rooted pads. -/
structure Footing (U : UFrame I) (roots : I → Foot K P Ω)
    (B : Package r C L) (x : r.A → ℝ) where
  Y (i) : (roots i).ar.C
  proj (i) : Mor (roots i).X (Y i)
  epi : ∀ᶠ i in U.f, ((roots i).ar.gen.map (proj i)).Epic
  trace : AR.TraceLadder U (fun _ => (K.d : ℝ)⁻¹)
    (fun i => (roots i).ladder) Y B.ladder (B.kit.row x)
  emit (v : r.V) (hv : r.world.addr v = none)
      {w J} (hw : 0 < w) (hJ : r.world.Short J) (a b : ℝ) :
    (((B.kit.loc v).emit 0 w J x).seg a b).range ≤
      trace.base.win v.val a b (fun i =>
        (((roots i).ar.winAt v.val a b).map (proj i)).push
          ((roots i).ar.sp v.val ((roots i).pad (J.profile w)) a b))

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
