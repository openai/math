module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EditionValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Aperture.ApertureHits
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.AG.Space.FiberSpot
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
import OAI.NumberTheory.Langlands.AG.LocalEtale
import OAI.NumberTheory.Langlands.AG.Immersion

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k] [FlatCyclesAPI R.k]
  [Ground.Basis R.toGround]
  {S : Shape R}
  [AngleLaw R] [LocalDegreeAPI R.k] [ChowPointAPI R.k]
  [CarrierAPI R.k] [ChartChowAPI R.k] [ChartDimAPI R.k] [S.BedAPI] [S.Canvas]

public lemma apertureRule [MeadowQP R.toGround] (h : Cadastre.Valid (edition S)) :
    ApertureRule S := by
  intro l _ X f hx hi b x hb
  have hp : PerfectQP X := PQPRep.domain
    (.of_immersion hx.charted (S.bed _).charted hx.closed.immersion) (Canvas.pqp l)
  have := hp.good
  have := hp.qcSepScheme
  have hc : ClosedImm (spot x) :=
    .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated
  have st := Stand.raw hx
  have iso := st.whir.iso x
  obtain ⟨G,F,c⟩ := st.cart
  obtain ⟨P,e,_⟩ := S.action_cart c
  obtain ⟨w⟩ := wheel P e hb
  have hf := hx.closed.mono
  refine ⟨inferInstance, ⟨hp,(OpenImm.of_isIso _).etale⟩, ?_,?_⟩
  · have hl := (MeadowQP.pqp (G:=R.toGround) (S.Wing l)).openImm loft_open.2
    have := hl.qcSepScheme
    have wo : IsolatedAt w.g (S.loftOrigin l) :=
      IsolatedAt.of_comp (g:= f ≫ wing (f.app x))
        (by rw [w.circle]; exact AngleLaw.isolation.span ..)
    obtain ⟨L,i,o,op,orig,fib⟩ := restrict_fiber_spot hx.charted
      (PerfectQP.pt ..) hl QcSepScheme.separated QcSepScheme.separated wo
    rw [w.origin] at fib
    exact ⟨L,i,o,_,(hl.openImm op).good,op,orig,fun _ _ => w.commute _ _,fib⟩
  obtain ⟨z,hz⟩ := (h hx hi b x hb).1
  have hm := R.meadow_strong (S.Wing l)
  have := hm.rep (.id_horiz _)
  have du := (pt_duality _).strong hm
  let μ := localDegree_lin (f ≫ wing (f.app x)) (spot x) du
  have iff (c) : edition S f b c ↔ μ (ECy.eval (𝟙 X) c) = 1 :=
    w.edition_iff hf hc iso
  have get (c) (n : μ c ≠ 0) := edict_extract hc du
    (f:= f ≫ wing (f.app x)) (c:=c) n
  intro c
  constructor
  · intro a
    refine ⟨a.hits hf,fun ha => (iff c).mpr ?_⟩
    rw [← (iff z).mp hz, ← sub_eq_zero,← map_sub]
    by_contra h
    obtain ⟨β,e⟩ := get _ h
    have := a.good
    rw [map_sub,ha β,a.hits hf hz β,sub_self] at e
    exact ptClass_ne_zero e.symm
  · intro he
    exact get _ (by rw [(iff c).mp he]; exact one_ne_zero)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
