module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EditionLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.AG.Functor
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

public lemma edition_valid_of
    (nz : ∀ {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l},
      Cup.Thin (S.gd l) (S.overhead l) f → IrreducibleSpace X.Pt →
      PerfectQP X → S.Whir f →
      ∀ x, ∃ c, S.wingMoment f x c ≠ 0) :
    Cadastre.Valid (edition S) := by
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
  constructor
  · have hm := R.meadow_strong (S.Wing l)
    have := hm.rep (.id_horiz _)
    have du := (pt_duality _).strong hm
    obtain ⟨z,hz⟩ := nz hx hi hp st.whir x
    refine ⟨(S.wingMoment f x z)⁻¹ • z,(w.edition_iff hx.closed.mono hc iso).mpr ?_⟩
    unfold wingMoment
    rw [← localDegree_lin_apply _ _ du,map_smul,map_smul,localDegree_lin_apply,smul_eq_mul]
    exact inv_mul_cancel₀ hz
  · intro c he
    rw [(S.weight l).formula hx hi x b hb,(w.edition_iff hx.closed.mono hc iso).mp he,Rat.cast_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
