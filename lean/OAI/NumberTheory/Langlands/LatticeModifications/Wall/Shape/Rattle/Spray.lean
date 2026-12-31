module

public import OAI.NumberTheory.Langlands.AG.Chern

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Reeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reflux
public import OAI.NumberTheory.Langlands.AG.Functor

/-!
# The push identity

The EQC/color and roof statements about this map are handled by Anthem,
slot by slot. This lemma doesn't need any equivariance assumptions; it
identifies the very cycles.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space QIdeal

variable {R : Roster} {S : Shape R} {l n : ℕ} [NeZero l] {T : Trait S}
    (M : Model (Layer.plain S l) T)
    (r : S.Rattle) (k : S.Fits n l)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E]

@[expose] def Spray (f : M.special.space ⟶ r.basin k) : Prop :=
  ∀ [Good (S.atlas l)],
    push f M.foam = r.token.act (pb.isPullback ..) ((S.atlasOp l).eval (ptClass _))

variable [PairProper R.p R.k R.n R.E] [CrossGap R.p R.k R.n R.E]
    [ChartChow R.k] [ChartChowAPI R.k]
    [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k]
    [ChartedAPI R.k] [EulerOnAPI R.k]

variable [EulerAPI R.k] [ChernAPI R.k]

lemma spray (v : M.Reflux) {f : M.special.space ⟶ r.basin k}
    (base : f ≫ pb.snd .. = M.special.base)
    (smell : ∀ z : r.Hot, ∃ e : Stamp M.space, e.sec.zeroSet ⊆ M.param.sec.zeroSet ∧
      z.Scent (f ≫ pb.fst .. ≫ pi.π _ z) (e.pull M.spIncl)) :
    r.Spray M k f := by
  have := v.surface.good
  have := v.model.good
  have c := v.range ▸ v.closed.carries
  have feeds : r.token.Feeds M.foam (f ≫ pb.fst ..) := by
    refine Op.feeds_family (fun z => (pair.fst_proper ..).rep) fun z => ?_
    obtain ⟨e,w,h⟩ := smell z
    rw [Model.foam, dite_eq_left (inferInstance : Good M.space), Category.assoc]
    refine Hot.Scent.feeds z c ?_ w h _
    rw [eulerAt_top (QC.unit_isLine _) _ c (by rfl)]
    let L : QC.Line M.space := ⟨_, QC.unit_isLine _⟩
    have eq : c1 L + c1 L = c1 L :=
      (c1_mul L L).symm.trans (c1_iso (QC.tensorLid _))
    exact add_left_cancel (eq.trans (add_zero _).symm)
  intro _
  rw [← v.push, ← base]
  exact feeds _ rfl (by rw [base]; exact v.base_prop.bproper_of_target v.base)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
