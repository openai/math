module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Enlarge
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Spectrum
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Generation
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.BlockPurity
import OAI.NumberTheory.Langlands.GaloisReciprocity.PartingClosure
import OAI.NumberTheory.Langlands.ExtendAlong

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open scoped Period.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical LocalWD.Canonical

open WeightMonodromy.Joint

attribute [local instance]
  compactGeneration _root_.OAI.NumberTheory.Langlands.WeightMonodromy.awayTheorem _root_.OAI.NumberTheory.Langlands.WeightMonodromy.goodPrimeTheorem blockPurity
  partingAPI

theorem spectra : Spectra := by
  exact prove_spectra jointNormalization jointEstimate

theorem ports : Ports := by
  intro F _ _ A _ _ _ _ f cf S unram
  obtain ⟨B, fin, grp, top, disc, q, i, cq, surj, comm, unr, lift⟩ :=
    PartingAPI.cut f cf S unram
  refine ⟨B, fin, grp, top, disc, q, i, cq, surj, comm, unr, ?_⟩
  intro K _ _ _ _ π cp D _ _ _ _ d
  exact FRep.extendAlong π cp i lift d

theorem enlargements : Enlargements := by
  exact enlarge ports jointNormalization spectra

end OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks
