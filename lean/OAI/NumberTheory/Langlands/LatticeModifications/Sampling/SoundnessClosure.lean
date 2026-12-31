module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Soundness
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SoundnessProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RasterProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AccessClosure
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JetLiftProof

/-! # Activating stress -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Wall

public theorem soundness (R : Roster) : Soundness R := by
  have := chartDim R.k
  have := chartedAPI R.k
  have := ultraChartedTheorem R.k
  have := raster R
  have := accessAPI R
  have := thirdAccessAPI R
  have orb (S : Shape R) : S.OrbitLaw := Concrete.orbitLaw S
  have := tubeAPI
  have := motionAPI
  have := readingAPI
  have := jetLiftAPI
  have := Berk.curvesAPI
  exact soundness_proof R (fun F =>
    (Berk.CurvesAPI.both ⟨fun _ => F.norm_constant,F.approx⟩ R.periodic).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
