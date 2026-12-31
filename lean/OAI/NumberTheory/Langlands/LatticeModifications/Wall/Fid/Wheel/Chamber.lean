module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Diviner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EditionLift
import OAI.NumberTheory.Langlands.AG.Space.FiberSpot
public import OAI.NumberTheory.Langlands.AG.LocalEtale

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {S : Shape R} {l : ℕ} [NeZero l]
  {X U : Space R.k} {f : X ⟶ S.atlas l}
  {P : Reframe.Raw S l X} {u : U ⟶ X} {y : U (baseAlg R.k)}
  {b : Badge S (baseAlg R.k)}

/-- The wheel constructed using action P. -/
@[expose] public def Wheel.Recovers (w : Wheel f b (u.app y)) (P : Reframe.Raw S l X) : Prop :=
  ∀ (A : R.Alg) (v : S.loft l A),
    w.g.app v = P.recover v (X.map (fromBase A) (u.app y))

variable [LocalDegreeAPI R.k] [ChartDimAPI R.k] [AngleLaw R] [ChartChowAPI R.k]

public lemma Wheel.chamber (hx : Charted X) (hu : PQPChart u) (hl : PerfectQP (S.loft l))
    (w : Wheel f b (u.app y)) (hw : w.Recovers P) : Nonempty (Chamber P u y) := by
  have s := pb.isPullback w.g u
  let o := s.lift (S.loftOrigin l) (spot y) (by rw [w.origin,spot_comp])
  have ht := hu.base (hl.rep hx _) s
  have h₁ : o ≫ pb.fst w.g u = S.loftOrigin l := s.lift_fst ..
  have h₂ : o ≫ pb.snd w.g u = spot y := s.lift_snd ..
  have := ht.good
  have := hl.good
  have iso : IsolatedAt (pb.snd w.g u) o :=
    IsolatedAt.of_comp (g:=u) (by
      rw [← s.w]
      exact (isolatedAt_etale ht.etale _).comp (by rw [h₁]; exact w.iso))
  have := ht.domain.qcSepScheme
  have := hu.domain.qcSepScheme
  obtain ⟨L,i,q,hi,hq,hf⟩ := restrict_fiber_spot hu.domain.charted
    (PerfectQP.pt ..) ht.domain QcSepScheme.separated QcSepScheme.separated iso
  rw [h₂] at hf
  have he : PQPChart i := ⟨ht.domain.openImm hi,hi.etale⟩
  refine ⟨L,_,he.comp ht.etale,q,by rw [← Category.assoc,hq,h₁],_,?_,hf,he.good⟩
  intro A v
  rw [← hw,← comp_app,← comp_app,Category.assoc,← s.w,Category.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
