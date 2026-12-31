module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Salinity
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WhirProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureWeight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleCycle
import OAI.NumberTheory.Langlands.AG.ClipTether
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Waves
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AuditClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.SeaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CanvasProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ClosureCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.ClosureBrackish

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory
open scoped AG.Concrete LatticeModifications.Concrete

private lemma contact {k : Type} [Field k]
    [ChowBM k] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ECyAPI k] :
    Contact k := by
  classical
  intro A B X Y f g p j sq T m n l he hr hv cx cy dx dy y hy z z' h
  let s : Set X.Pt := {ptMap j y}
  have e : ECy.clip s z = ECy.clip s z' := by
    refine ECy.ext_coeff cx dx fun x hx => ?_
    rw [ECy.coeff_clip cx dx _ _ _ hx, ECy.coeff_clip cx dx _ _ _ hx]
    split
    · rename_i hx'
      rw [Set.mem_singleton_iff] at hx'
      subst x
      exact h hx
    · rfl
  have aux (z : ECy X m) :=
    ECy.coeff_clip cy dy (ptMap j ⁻¹' s) (T.app sq n z) _ hy
  simp only [Set.mem_preimage, s, Set.mem_singleton_iff, ite_true,
    hv.clip_app hr sq cx dx he] at aux
  rw [← aux z, ← aux z', e]

open Shape
attribute [local instance]
  bedAPI_closed
  Ground.basisTheorem angleLawTheorem wingIsolationTheorem
  Ground.meadowQPTheorem
  roomLawTheorem
  canopyAPI_closed
  J.allValid

public theorem waves {R : Roster} {D : Setting R} (S : Shape R) (ω : Brine D) :
    ∃ ν, Waves S ω ν := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  have : S.Canvas := canvas
  have : AG.Slick R.k := AG.slick _
  have : BrineAPI S := brineAPI S
  refine waves_core contact ?_ ω
  intro O _ σ _ d C
  have h := spring C
  refine ⟨h, fun p le hd hi => armada_closed S C.r ⟨h.firm.sp, hi, hd⟩ C.valid.layer
    ((GD.Pixel.stage_narrow h.firm.sp (special_airy h.firm.sp) le).comp h.stage), ?_⟩
  intro H k
  exact ⟨audit C.valid C.dim C.proper k, fun sel still => Bill.lights h.firm sel still k.proper⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
