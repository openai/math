module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Arrow geometry over a roof chart

In particular only one regular affine test will be needed on the exact chart:
the entire arrow space. The finite-level actor-source map is affine by the
court calculation (V); the second restriction to the roof chart in the arrow
range is affine, using separatedness of the model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

lemma Reframe.coax_affine_src {R : Roster} {S : Shape R} {X : Space R.k}
    {q : X ⟶ S.inputs} {m : ℕ} (P : Reframe m q) :
    Affine P.gd.src := by
  have perf {U : Space R.k} (h : IsAffine U) : IsAffine (U.onCore R.p) := by
    have := h.isIso_corePerfection R.p
    exact (Affine.of_isIso (U.corePerfection R.p)).isAffine (h.perfection R.p)
  have hx : IsAffine (S.festival m) := perf (S.court_affine m)
  have hy : IsAffine S.inputs := perf S.inputsOrd_affine
  exact (hx.affine hy (S.theme m)).base (mask_isPullback m q)

namespace PortArrow

variable {k : Type} [Field k] {X Y : Space k} (G : GD X) (f : Y ⟶ X)

def first : (G.restrict f).arr ⟶ pb G.src f :=
  pb.lift (G.restrictMap f).arr (G.restrict f).src (by
    ext A a
    exact a.edge.1)

lemma first_square :
    IsPullback (G.restrict f).tgt (first G f) f (pb.fst G.src f ≫ G.tgt) := by
  apply isPullback_of_app
  · ext A a
    exact a.edge.2.symm
  · intro A a b he ha
    exact GD.Restrict.Arrow.ext (congrArg (·.val.2) ha) he (congrArg (·.val.1) ha)
  · intro A x y eq
    exact ⟨⟨y.val.2,x,y.val.1,y.2,eq.symm⟩,rfl,rfl⟩

lemma restrict_affine (hx : Separated (toPt X)) (hy : IsAffine Y) (a : Affine G.src) :
    IsAffine (G.restrict f).arr := by
  have hf : Affine f := (hy.affine .pt _).of_comp hx
  exact (hf.base (first_square G f)).isAffine ((a.pb_snd f).isAffine hy)

lemma restrict_charted [ChartedAPI k] (hx : Charted X) (hy : Charted Y) (a : G.Airy) :
    Charted (G.restrict f).arr := by
  have h := a.base (pb.isPullback G.src f) hy
  exact ChartedAPI.Charted_pullback hy h.1 hx (first_square G f)

lemma restrict_src_open (hy : Charted Y) (a : G.Airy)
    (hf : ∀ {U V : Space k} {s : V ⟶ Y} {t : V ⟶ U} {u : U ⟶ X},
      IsPullback s t f u → IsOpenMap (ptMap t)) :
    IsOpenMap (ptMap (G.restrict f).src) := by
  change IsOpenMap (ptMap (first G f ≫ pb.snd _ _))
  rw [show ptMap (first G f ≫ pb.snd G.src f) = ptMap (pb.snd G.src f) ∘ ptMap (first G f)
    from funext (ptMap_comp _ _)]
  exact (a.base (pb.isPullback G.src f) hy).2.comp (hf (first_square G f))

end PortArrow

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
