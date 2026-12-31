module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weft

/-!
# Weft self-pair via correspondence augmentation

The self-pair scalar is first computed via correspondence composition.
Here we show this gives the same as the integral formula with the weft
restricted on its support. More generally, we relate composition
of creation-contraction and class pairing for any lobe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG CategoryTheory Space

section
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]

private lemma int_one {X Y : Space k} {f : Y ⟶ X} (hf : BRep f) (α : Op f) :
    α.integral 1 = α.post f (Category.comp_id f) := by
  rw [Op.integral_def, show (1 : A Y) = Op.unit Y from rfl, Op.thenAs_unit _ hf]

private lemma int_bind [ProperCancel (Space k)]
    {X Y Z U V : Space k} {f : Y ⟶ X} {g : V ⟶ U} {h : Z ⟶ X}
    (hf : BProper f) (hg : BProper g) (hh : BProper h)
    (a : Y ⟶ U) (b : pb g a ⟶ Z) (e : b ≫ h = pb.snd g a ≫ f) (α β) :
    (Op.bind a b e α β).integral 1 = α.integral (A.pull a (β.integral 1)) := by
  have hs := hg.base (pb.isPullback g a)
  have hb : BProper b := .of_comp (e ▸ hs.comp hf) hh.rep
  rw [Op.bind_apply, Op.integral_post _ hh hb, map_one (A.pull _),
    Op.pull_integral β hg (pb.isPullback ..), map_one (A.pull _)]
  exact Op.integral_thenAs _ _ hf hs rfl 1

end

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}
  [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]

/-- Augment a correspondence by integrating against chain orientation. -/
def Corr.augment : Corr p k u v →ₗ[ℚ] A (latSpace p k n E) :=
  (Op.postₗ _ (Category.comp_id _)).comp rel

variable [ChainOrientationLaws p k n E] [PairProper p k n E]

private lemma int_rel (α : Corr p k u v) x :
    (Corr.rel α).integral x = (chain.orient ..).integral (α.integral x) :=
  Op.integral_thenAs _ _ (chain.src_proper ..) (pair.fst_proper ..) rfl _

lemma Corr.augment_apply (α : Corr p k u v) :
    augment α = (chain.orient ..).integral (α.integral 1) := by
  rw [← int_rel,
    int_one ((pair.fst_proper ..).comp (chain.src_proper ..)).rep]
  rfl

variable [ProperCancel (Space k)]

lemma Corr.augment_then (α : Corr p k u v) (β : Corr p k v w) :
    augment (thenCorr α β) =
      (rel α).integral (A.pull (pair.snd ..) (β.integral 1)) := by
  erw [augment_apply, thenCorr, int_bind (pair.fst_proper ..) (pair.fst_proper ..)
    (pair.fst_proper ..), int_rel]

lemma Corr.augment_id :
    augment (id p k ([] : List (Step n E))) = 1 := by
  erw [augment_apply, chain.orient_nil, id, graph,
    Op.integral_post _ (pair.fst_proper ..) (BProper.of_comp
      (show BProper (𝟙 _) from .id _) (pair.fst_proper ..).rep),
    map_one (A.pull _), Op.unit, BEquiv.integral_one, BEquiv.integral_one]

lemma Lobe.weigh_eq (l : Lobe p k w) (hp : l.Proper)
    (α : Op l.base) (β : Op l.path) :
    l.weigh α β =
      Corr.augment (Corr.thenCorr (l.create α) (l.contract β)) := by
  rw [Corr.augment_then, rel_create,
    Op.integral_post _ ((pair.fst_proper ..).comp (chain.src_proper ..)) hp.into,
    contract, Op.postₗ_apply, Op.integral_post _ (pair.fst_proper ..) hp.out,
    map_one (A.pull _), ← A.pull_comp, pairIn_snd, int_one hp.path.rep]
  rfl

variable [TileOrientation p k n E] [TileOrientationLaws p k n E]
  [CorrMatrix p k n E] [CorrMatrixLaws p k n E] [InsertionLaws p k n E]

/-- Integrated self-intersection from the localization formula. -/
theorem weftSelfPair : WeftSelfPair p k n E where
  self_pair {w} a := by
    let l := a.lobe p k
    have hp := a.lobe_proper p k
    erw [← l.overlap_eq hp.path (a.weft p k) (a.tileChain_self p k)]
    change l.weigh (a.tileOrient p k) (a.weft p k) = _
    erw [l.weigh_eq hp]
    change Corr.augment (Corr.thenCorr (a.create p k) _) = _
    rw [← a.transpose_create p k, (a.create_insertion p k).self_pair, map_smul,
      Corr.augment_id]

end OAI.NumberTheory.Langlands.LatticeModifications
