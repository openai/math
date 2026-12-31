module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.LatticeModifications.CampusGain
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close

open Compression

public theorem feedbackKit : FeedbackKit := by
  let : ShellAPI := ShellProof.shellAPI
  let : RipeAPI := ShellProof.ripeAPI
  let : SpliceAPI := Compression.Closure.spliceAPI
  let : ThermalAPI := Compression.Closure.thermalAPI
  let : ThermalNaturalAPI := Compression.Closure.thermalNaturalAPI
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.feedbackKit
