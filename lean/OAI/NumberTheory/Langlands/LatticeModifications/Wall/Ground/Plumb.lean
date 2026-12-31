module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.MassPush
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.PerfectionPullback

/-! Measuring by projection to ordinary affine space. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
open _root_.CategoryTheory AG Space

variable (G : Ground) (ι : Type)

private lemma perf : PerfectEquiv G.p (G.meadowFlat ι) :=
  .comp (.of_isIso _ _) (.proj _ _)

public lemma isolated_flat (x : pt G.k ⟶ G.meadow ι) :
    IsolatedAt (G.meadowFlat ι) x :=
  ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ h => (perf G ι).isHomeomorph.injective h⟩

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [ChowModelAPI G.k] [FlatBasic G.k]

private lemma mass {X : Space G.k} [Good X] (x : pt G.k ⟶ X) (z : CH X)
    [Subsingleton X.Pt] : massAt (bpt x) z = ptDeg G.k (push (toPt X) z) := by
  have ho : IsOpen ({bpt x} : Set X.Pt) := by
    rw [Set.eq_univ_of_forall (s:={bpt x}) (fun _ => Subsingleton.elim ..)]
    exact isOpen_univ
  rw [← push_id (x:=z), massAt_push_hit (.id _) ho (fun _ => Subsingleton.elim ..)]
  rw [push_id]
  rfl

variable [Fintype ι] [CycleAPI G.k] [Good (pt G.k)] [Basis G]

private lemma degree (x : pt G.k ⟶ G.meadow ι) :
    (Basis.core_equiv (G:=G) ι).op.localDegree x = 1 := by
  let f := G.meadowFlat ι
  let P := pb f (x ≫ f)
  have sq := pb.isPullback f (x ≫ f)
  have pi := ((perf G ι).base sq).isHomeomorph.injective
  have : Subsingleton P.Pt := ⟨fun a b => pi ((eq_basePt _).trans (eq_basePt _).symm)⟩
  have eq := Basis.core_equiv (G:=G) ι
  have := eq.proper.rep sq
  unfold Op.localDegree
  rw [mass G, show toPt P = pb.snd _ _ from Subsingleton.elim ..,
    eq.push_op,ptDeg_ptClass]

public lemma degree_flat [LocalDegreeAPI G.k] [ChowPointAPI G.k]
    {X : Space G.k} [Good X] {f : X ⟶ G.meadow ι} {x : pt G.k ⟶ X}
    (h : IsolatedAt f x) (z : CH X) :
    localDegree f x z ((G.meadowOp ι).eval (ptClass _)) =
      localDegree (f ≫ G.meadowFlat ι) x z (fundamental _) := by
  have hm := G.meadow_strong ι
  have ha := (Basis.ordinary_space (G:=G) ι).toStrong
  have := hm.rep (.id_horiz _)
  have := ha.rep (.id_horiz _)
  have da := (pt_duality _).strong ha
  have dm := (pt_duality _).strong hm
  rw [fundamental,localDegree_comp h (isolated_flat ..) z dm da]
  rw [G.meadowOp_eq, Op.chain, Op.thenAs_eval _ _ _ (Basis.core_equiv _).proper.rep,
    localDegree_eval da (Basis.core_equiv _).op,degree,mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
