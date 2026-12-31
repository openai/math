module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Island
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.NormalizationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Fiducial
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.ClosureStagger
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureWeight
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
open AG Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R}

attribute [local instance] Shape.bedAPI_closed

public theorem spring {D : Setting R} {O : Layer S} [NeZero O.level]
    {σ : Type} [Finite σ] {d : ℕ} (C : Coast D O σ d) :
    Spring C := by
  let := Fintype.ofFinite σ
  have hd : d = S.dim + Nat.card σ := by rw [C.dim, Nat.card_eq_fintype_card, Shape.card_rung]
  have p := Fid.Source.deck_pass C.valid hd
  have b := C.valid.layer.bed
  exact ⟨b.charted, b.fresh.toAiry, p.firm, special_stage p.firm.sp C.proper,
    (p.pixel _).2.1, p.wet _⟩

attribute [local instance] weightAtlasAPI J.allValid

public theorem armada_closed (S : Shape R) : Armada S := by
  exact armada (Fid.fiducial S).2.2.2.2.2.2.diviner (Fid.stagger_closed S).2

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
