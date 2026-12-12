module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecConversion
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecBasesUnique
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRun
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecCover

/-!
# Conversion proof
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

theorem Conversion.assemblyStep
    [GeneratorInput] [GQOrbit] [CellEnum] [BettiBasisAPI] [EDR]
    (gm : Geometry) : Conversion where
  externalA pp g := {
    geometry := gm
    label := Label.exists_label
    input := Problem.admits gm
    frames := fun x X => (fits_sound pp gm g x X).1
    bases_unique_rat := bases_unique _ GeneratorInput.rat _ (by eff)
    bases_unique := fun K _ => bases_unique _ (can_base_nf K) _ (by eff)
    frames_unique := fun x => x.expr.frames_unique pp
    coverage := fun K _ => coverage pp K gm g
    complete := complete pp g
    compute := compute pp g
    spanning := spanning_admits
    test := query pp g
  }

end OAI.NumberTheory.Transcendence.Effective.Codec
