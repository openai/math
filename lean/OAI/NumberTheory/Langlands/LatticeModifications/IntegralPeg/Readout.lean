module

public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Rule
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Parcel
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-! Side conditions for interpreting Rule, including scalar readout. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Good (pt k)]
  (n : ℕ) (E : Type)

structure Readout : Prop where
  aux {Y : Space k} (p : BProper Y.toPt) (U : Space k) :
    BProper (prod.fst : U ×ₛ Y ⟶ U)
  point {Y : Space k} (p : BProper Y.toPt) (y : pt k ⟶ Y) :
    BProper y
  pinning {Y : Space k} (p : BProper Y.toPt) (y : pt k ⟶ Y) (U : Space k) :
    BProper (pin U y)
  src (w : List (Step n E)) :
    BProper (chain.src p k w)
  back (σ : Equiv.Perm E) (w : List (Step n E)) (l : ℕ) :
    BRep (returnLeg.drop w l (latSpace.F p k n 1 σ) (𝟙 _)) ∧
    BRep (bare (k := k) p σ w l) ∧
    ∀ {m : ℕ} (h : (l : ℕ∞) ≤ m),
      BRep (returnLeg.lower w (latSpace.F p k n 1 σ) (𝟙 _) h)
  project {σ : Equiv.Perm E} {w : List (Step n E)}
    {a t l : ℕ} {x : pt k ⟶ marked p k σ w}
    (r : MarkRange w a t l) (hx : marked.MapsBounded x a) :
    BProper (uBranch.project t l x)
  measure (w : List (Step n E)) {Y : Space k} (py : BProper Y.toPt)
    (α : Op (source p w Y)) {X : Space k} {i : X ⟶ _}
    (s : IsPullback i X.toPt (source p w Y) (latSpace.stdHom ..)) :
    scalar α = chDeg X (α.act s (ptClass k))

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [MarkerProper p k n E]

lemma readout [CycleAPI k] : Readout p k n E where
  aux := auxiliary
  point := properDot
  pinning := pinProper
  src _ := chain.src_proper ..
  back _ _ _ := ⟨(returnLeg.strong_orientDrop ..).rep,
    (returnLeg.strong_orient ..).rep, fun _ => (returnLeg.strong_orientLower ..).rep⟩
  project r hx := uBranch.homecoming r hx
  measure w Y py α X i s := by
    have h := (auxiliary py _).comp (chain.src_proper p k w)
    change number (A.pull _ (sumOut α)) = _
    rw [← sumOut_base h s]
    change ptDeg k ((sumOut (α.base s)).eval (ptClass k)) = _
    rw [sumOut, Op.post_eval _ (h.base s) (.id _), Op.base_eval]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
