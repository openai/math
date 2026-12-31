module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit.Top
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Run
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Finish
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Plunge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Weak
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.PilotProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepLitProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Proof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion.FarProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.AnchorClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.BandProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Closure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ParcelClosure
import OAI.ArithmeticGeometry.Langlands.Pack.Closure
import OAI.NumberTheory.Langlands.EN.PredictionClosure
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

/-!
# Assembly: the arithmetic height certificate
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open ArithmeticGeometry.Langlands

theorem heights_sharp {K : Type} [Group K] [TopologicalSpace K]
    (M : Mission) (τ : URep K) (h : Nat.Primes → K)
    (sup : M.Supply) (tr : M.Traces τ h) : Nonempty (TopPack τ M.d M.good h) := by
  have laws := Band.theorem_proved
  let := EN.predictionResults
  let := EN.readingComparisonResults
  let := frameAPI
  let := cornerAPI
  let := anchor
  let := Literal.literalAPI
  let := deepLit_proof
  have transfers := Track.transfers sup laws pressure
  let := Excursion.mesh pressure
  let := Excursion.deep pressure
  let := Sweep.obstruction_api pressure
  let := Sweep.helm
  have sweeps := Dive.sweeps laws sup Dive.probe Dive.descend
  let := parcelAPI laws pressure
  exact Summit.top tr Pack.paper8Arithmetic transfers sweeps (ParcelAPI.localPack M sup)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
