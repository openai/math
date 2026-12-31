module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Relay

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerSweepLaw.Sweep
public import OAI.NumberTheory.Langlands.AG.Excision
import OAI.NumberTheory.Langlands.AG.Op.ColumnCap

/-!
# Sweeping with an auxiliary factor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

section

variable {k : Type} [Field k] (P : Space k)
  {X Y Z W : Space k} {a : Z ⟶ Y} {f : Y ⟶ X} {g : Z ⟶ X}

lemma aboard {b : Z ⟶ W} {h : W ⟶ X}
    (s : IsPullback a b f h) :
    IsPullback (prod.map a (𝟙 P)) (prod.map b (𝟙 _)) (prod.map f (𝟙 _)) (prod.map h (𝟙 _)) :=
  prod.map_pb s (IsPullback.of_horiz_isIso ⟨rfl⟩)

variable [BM (Space k)] [Biv (Space k)] {P} (c : A P)

/-- Formula used in `principal`. -/
def broad (x : Op f) : Op (prod.map f (𝟙 P)) :=
  Op.capOut (A.pull prod.snd c) _ (x.base (prod.map_fst_pb ..))

private lemma broad_in (hf : BRep f) (x : Op f) :
    broad c x = Op.capIn (A.pull prod.snd c) _ (x.base (prod.map_fst_pb ..)) := by
  rw [Op.capIn_eq_capOut (hf.base (prod.map_fst_pb ..)), ← A.pull_comp]; rfl

private lemma broad_base {b : Z ⟶ W} {h : W ⟶ X}
    (s : IsPullback a b f h) (hf : BRep f) (x : Op f) :
    broad c (x.base s) = (broad c x).base (aboard P s) := by
  rw [broad, broad, Op.capOut_base _ (hf.base (prod.map_fst_pb ..)), ← A.pull_comp,
    Op.base_base, Op.base_base]
  rfl

private lemma broad_post (ha : BProper a) (hf : BRep f) (z : Op g)
    (e : a ≫ f = g)
    (e' : prod.map a (𝟙 P) ≫ prod.map f (𝟙 P) = prod.map g (𝟙 P)) :
    broad c (z.post a e) = (broad c z).post _ e' := by
  subst g
  rw [broad_in _ hf, broad_in _ (ha.rep.comp hf),
      Op.post_base _ ha hf _ (prod.map_fst_pb ..) e' (prod.map_fst_pb ..)]
  exact Op.thenAs_post _ _ (BRep.id _) (ha.base (prod.map_fst_pb ..))
    (hf.base (prod.map_fst_pb ..)) e' (Category.comp_id _) (Category.comp_id _) e'

private lemma broad_then (ha : BRep a) (hf : BRep f) (z : Op a) (y : Op f) :
    broad c (y.thenOp z) = (y.base (prod.map_fst_pb ..)).thenAs (broad c z) rfl := by
  unfold broad
  rw [Op.thenAs_capOut (hf.base (prod.map_fst_pb ..)) (ha.base (prod.map_fst_pb ..))]
  exact congrArg _ (Op.thenAs_base y z (e := rfl) hf ha (prod.map_fst_pb f P)
    (prod.map_fst_pb ..) (r := prod.map (a ≫ f) (𝟙 P)) rfl (prod.map_fst_pb ..))

private lemma broad_cut {b : Z ⟶ W} {h : W ⟶ X}
    (s : IsPullback a b f h) (hf : BRep f) (hh : BProper h)
    (i : Op h) (d : Op b) :
    broad c (i.cutPush s d) =
      (i.base (prod.map_fst_pb ..)).cutPush (aboard P s) (broad c d) := by
  unfold Op.cutPush
  rw [broad_post _ (hh.base s.flip) hf _ _ (aboard P s).w, broad_then _ (hf.base s) hh.rep]
  rfl

end

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]
    [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

lemma principal_broad [Orientation R.k] {S : Shape R} {i : R.I}
    (L : SlotLevel (S.profile i).word) (e : Ray S i) (x : S.Scroll i L.a) :
    principal L e x = broad (S.trimPower i e.exp) (bounded.pd L.t L.l x) := rfl

open uGear Corr

variable (R) in
def BroadSweep : Prop :=
  ∀ {A u v B : List (Step R.n R.E)} {a t l : ℕ}
    (r : MarkRange (A ++ (u ++ B)) a t l)
    (r' : MarkRange (A ++ (v ++ B)) a t l)
    (c : Corr R.p R.k u v) {P : Space R.k} (pow : AG.A P)
    (x : Op (bounded R.p R.k R.σ (A ++ (v ++ B)) a).toPt),
    BProper (uBranch.pieceProject R.p R.k R.σ (A ++ (u ++ B)) a t l) ∧
    BProper (uBranch.pieceProject R.p R.k R.σ (A ++ (v ++ B)) a t l) ∧
    BProper (fst R.p R.k R.σ A u v B l) ∧
    broad pow (bounded.pd t l (bounded.act (transpose (left A (right B c))) x)) =
      ((Op.base c (core_isPullback ..)).base (prod.map_fst_pb ..)).cutPush
        (aboard P (rim_pb ..))
        ((broad pow (bounded.pd t l x)).base (aboard P (spoke_pb _ _ _ r r')))

variable (R) in
theorem broadSweep [Orientation R.k] [BranchExcisionAPI R.k]
    [MarkerSweepLaw R.p R.k R.n R.E]
    [MarkerAPI R.p R.k R.n R.E] [PairProper R.p R.k R.n R.E] : BroadSweep R := by
  intro A u v B a t l r r' c P pow x
  have hu := (MarkerAPI.piece_branch (p := R.p) (k := R.k) (σ := R.σ) r).bproper
  have hv := (MarkerAPI.piece_branch (p := R.p) (k := R.k) (σ := R.σ) r').bproper
  have hh := (PairProper.proper (p := R.p) (k := R.k) u v).base
    (core_isPullback R.p R.k R.σ A u v B l)
  refine ⟨hu,hv,hh,?_⟩
  rw [MarkerSweepLaw.sweep r r', broad_cut _ _ hu.rep hh, broad_base _ _ hv.rep]

section
variable {S : Shape R} [Orientation R.k]

omit [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

lemma same_aux_rotor (r : S.Rotor) (i : R.I) (e : (S.profile i).Aux → ℕ)
    {X : Space R.k} (x : Op X.toPt) :
    S.auxOrient = r.dst.auxOrient ∧ S.trimPower i e = r.dst.trimPower i e ∧
      sideTerm S i e x = sideTerm r.dst i e x := ⟨rfl,rfl,rfl⟩

lemma same_aux_rattle (r : S.Rattle) (i : R.I) (e : (S.profile i).Aux → ℕ)
    {X : Space R.k} (x : Op X.toPt) :
    S.auxOrient = r.dst.auxOrient ∧ S.trimPower i e = r.dst.trimPower i e ∧
      sideTerm S i e x = sideTerm r.dst i e x := ⟨rfl,rfl,rfl⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
