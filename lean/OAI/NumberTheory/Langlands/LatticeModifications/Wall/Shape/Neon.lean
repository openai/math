module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SignLaw
public import OAI.NumberTheory.Langlands.AG.VSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper

/-!
Geometry of core signs
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

attribute [local instance] Tidy.perfect
instance perfect_poles [S.Tidy] : PerfectLocal R.p S.poles := by
  unfold poles hall pole
  infer_instance

instance perfect_plate [S.Tidy] (t m : ℕ∞) : PerfectLocal R.p (S.plate t m) := by
  unfold plate hall
  infer_instance

instance perfect_cores [S.Tidy] (a : ℕ) : PerfectLocal R.p (S.cores a) := by
  unfold cores hall
  infer_instance

lemma perfect_lease [S.Tidy] (t : ℕ∞) (h : S.Fits m l) {Y : Space R.k}
    [PerfectLocal R.p Y] (f : Y ⟶ S.poles) : PerfectLocal R.p (S.lease t h f) := by
  unfold lease port
  infer_instance

variable [ChowBM R.k] [BMLaws (Space R.k)]
variable [MarkProper R.p R.k R.n R.E] [MarkerProper R.p R.k R.n R.E]

lemma shore_proper {t m a : ℕ} (r : S.PortRange a t m) :
    BProper (S.shore t m (S.coreIncl a)) := by
  change BProper (S.shore t m (S.hallMap (S.coreSlots a)))
  rw [← S.quay_project _ _ (S.coreSlots a)]
  refine (BProper.iso _).comp (S.hall_stable _ (fun _ => BProper.iso _) BProper.comp
    (fun h => h.base) ?_)
  intro i
  exact MarkerProper.project (r i) bounded.ι_mapsBounded bounded.proper

lemma signLaw [ChowModelAPI R.k] [CourtyardAPI R.k] [S.Tidy] : S.SignLaw where
  pqp {a q} h := by
    have hx := S.atlas_pqp q.l
    have : Good (S.atlas q.l) := by
      obtain ⟨p,_,_,_,Y,hy,⟨e⟩⟩ := hx
      have : Good Y := ChowModelAPI.qp_good Y
      exact (BRep.iso e.hom).source
    have := S.perfect_lease q.t h.fits (S.coreIncl a)
    have : Good h.sign := (S.shore_proper h.safe).rep (pb.isPullback _ (S.run h.fits))
    exact perfectQP_via_model R.p _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
