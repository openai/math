module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
public import OAI.NumberTheory.Langlands.MatricesCellTransfer
public import OAI.NumberTheory.Langlands.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Multi
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Separation

/-! # Construction over fraction field of full coefficients -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {u v w : List (Step n E)}



variable (p k n E)
  [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  [AffineHomotopyAPI k] [ChowModelAPI k] [ProjChowAPI k]
  [ChernAPI k] [Good (pt k)] [ChowPointAPI k] [GradeLaw (Space k)]
  [HomogeneousSeeds (Space k)]
  [JetAcyclic p k 1 (E × Fin n)] [Panorama p k 1 (E × Fin n)] [Framing p k 1 (E × Fin n)]
  [CellCount p k n E] [Framing p k n E]
  [ChainOrientationLaws p k n E] [PanelNormalization p k n E]
  [Grass.API] [GrassExpansionAPI k]

lemma exists_rail : ∃ (K : Type 1) (_ : Field K), Nonempty (Rail p k n E K) := by
  have env := coeffEnvelope p k (E × Fin n)
  have : IsDomain (A (torus p k n E)) := env.domain
  let L := FractionRing (A (torus p k n E))
  let φ := algebraMap (A (torus p k n E)) L
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hm : Function.Injective (φ.comp (charMap p k n E).toRingHom) := hi.comp env.injective
  let ι : Frac n E ℚ →+* L := IsFractionRing.lift hm
  have e (c) : φ (charMap p k n E c) = ι (algebraMap _ _ c) :=
    (IsFractionRing.lift_algebraMap hm c).symm
  refine ⟨L,inferInstance,⟨φ,ι,hi,e,env.bij,?_,?_,(fun h => input_detect h),
    theater_generated p k n E,(fun h => site_apart p k h),?_⟩⟩

  · intro x m h
    obtain ⟨c,d,f⟩ := env.parts x m
    exact ⟨c,d,f.trans (h.part_self (.id _))⟩
  · exact fun σ => ⟨IsFractionRing.ringEquivOfRingEquiv σ,
      fun x => (IsFractionRing.ringEquivOfRingEquiv_algebraMap σ x).symm⟩
  · intro u
    refine ⟨(chain.src_proper ..).rep,_,_,_,pb.isPullback ..,site p k,(fun _ => rfl),
      (fun _ => rfl), multi_fixed _ _ (fun _ => rfl) ?_⟩
    intro a i
    simpa [charMap,z] using e (MvPolynomial.X (a,i))

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
