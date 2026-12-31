module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Neon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PortLaw
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Separated

/-!
Core PQP, singleton plate finite via branch.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

class Store : Prop where
  pqp (a : ℕ) : PerfectQP (S.cores a)

lemma store [S.Tidy] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChowModelAPI R.k] [Good (pt R.k)]
    [TrimOrientLaws R] [MarkProper R.p R.k R.n R.E] :
    S.Store where
  pqp a := by
    have c : BProper (toPt (pi (fun i => (S.coreSub a i).space))) :=
      (BProper.pi_map (r := fun i => (S.coreSub a i).space.toPt)
        (fun _ => bounded.proper)).base (center_pb _)
    have d : BProper (S.cores a).toPt :=
      (c.base (prod.isPullback ..)).comp (TrimOrientLaws.aux S)
    have := d.rep.source
    exact perfectQP_via_model R.p _

variable [S.Store] [ChartedAPI R.k] {a t : ℕ} {x : pt R.k ⟶ S.poles}

lemma within_cores_branch (hx : S.WithinCores x a) : Branch hx.lift := by
  have := (Store.pqp (S:=S) a).qcSepScheme
  suffices h : ClosedImm hx.lift by
    -- Closed immersion is automatically branch.
    have : Mono hx.lift := ⟨fun _ _ _ => Subsingleton.elim ..⟩
    exact ⟨h.finiteMap, .of_isIso ..⟩
  refine .of_comp (g:=toPt _) ?_ QcSepScheme.separated
  rw [show hx.lift ≫ toPt _ = 𝟙 _ from Subsingleton.elim ..]
  exact .of_isIso _

lemma shore_finite [S.PortLaw] (r : S.PortRange a t m) (hx : S.WithinCores x a) :
    FiniteMap (S.shore t m x) :=
  (PortLaw.shore r hx (S.within_cores_branch hx)).finiteMap

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
