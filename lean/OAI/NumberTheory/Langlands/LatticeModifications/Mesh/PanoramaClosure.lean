module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.PanoramaAPI
public import OAI.NumberTheory.Langlands.TangentAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Draw
import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Master
import OAI.NumberTheory.Langlands.BackendProof
import OAI.NumberTheory.Langlands.BF.SingularClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

theorem panoramaAPI [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}]
    [BT.AptAPI.{0}] [TangentAPI.{0,0}] : PanoramaAPI := by
  exact (Palette.master Backend.estimate).panorama (by intros; infer_instance)

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
