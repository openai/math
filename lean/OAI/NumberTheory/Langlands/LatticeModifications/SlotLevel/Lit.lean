module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Sector
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorate
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
public import OAI.NumberTheory.Langlands.LatticeModifications.Tray
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.Rep
import OAI.NumberTheory.Langlands.AG.Beam
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-!
# Lit formulas at slot level

In bivariant theory, after pulling back a `petal`:
* On the chosen eye patch, read off the answer pigment.
* For creation, after any base change lit above eye,
  it is blinking decorated with pigment, promoted from eye
  support to palette cap.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
open AG Space _root_.CategoryTheory uBranch Set

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {w : List (Step n E)} (L : SlotLevel w) (c : Mosaic w)
variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]

abbrev lit (z : Postmark p k n σ L.a) := c.chroma L.range (L.wrap p k σ) z

section
variable (p k σ)

omit [Finite E] [Biv (Space k)] [TrayAPI p k n E] in
private lemma spine_brep [BMLaws (Space k)] [MarkerProper p k n E] [MarkProper p k n E] :
    BRep (L.spine p k σ) :=
  (MarkerProper.project L.range marked.mapsBounded_piece bounded.proper).rep

private lemma embark [BMLaws (Space k)] [ChowModelAPI k] :
    BProper (L.wrap p k σ).embark :=
  .of_comp_mono (g := locus.incl _) (L.wrap p k σ).classifier.closedImm.bproper

end

variable [Orientation k] [BMLaws (Space k)] [ChowModelAPI k] [CycleAPI k]
  [FlatBasic k] [AffineEtaleAPI k]
  [ChainOrientation p k n E] [TileOrientation p k n E]
  [JetOrientation p k n E] [MarkerOrientation p k n E]
  [MarkerProper p k n E] [MarkProper p k n E]
  [MarkerAPI p k n E] [PostmarkAPI p k n E] [Pristine p k n E]

variable (z : Postmark p k n σ L.a)
variable {B D V : Space k}
  (g : B ⟶ palette (L.spine p k σ) Unit)

lemma petal_lit
    {x : Op (bounded p k σ w L.a).toPt} {u : A (c.tile p k)}
    (hx : c.Answer z x u)
    {i : B ⟶ c.eye p k σ L.l}
    (eye : g ≫ palette.proj _ _ = i ≫ c.lid ..)
    (hit : ∀ b, ptMap g b ∈ L.lit c z)
    {a : B ⟶ locus (L.cape p k σ Unit)}
    (sq : IsPullback a (𝟙 _) (locus.incl _) g) :
    (EO.op (L.petal p k σ x)).base sq = A.pull (i ≫ c.iris ..) u := by
  let patch := c.patch L.range (L.wrap p k σ) z
  obtain ⟨s,sel,rfl⟩ := patch.lift eye hit
  rw [op_petal, A.pull_comp]
  exact palette.Wrap.focus_lit _ _ (L.spine_brep ..)
    (locus.proper (L.closed_cape ..)).rep (L.embark ..) (c.views_pb ..)
    (c.open_select L.range z).bsmooth.flat
    ((c.finite_look L.range z).affine.bsmooth_etale patch.etale).flat
    (Locally.etale_diag patch.etale)
    rfl _ (hx.pd L.range) sel sq

abbrev stained (u : A (c.tile p k)) : Op (c.lid p k σ L.l) :=
  (c.blink p k σ L.l).thenAs (A.pull (c.iris ..) u) rfl

lemma petal_cross
    [Mosaic.DecorateLaw p k n E] (u : A (c.tile p k))
    {f : D ⟶ c.eye p k σ L.l} {d : D ⟶ B}
    (eye : IsPullback f d (c.lid ..) (g ≫ palette.proj _ _))
    (hit : ∀ x, ptMap (d ≫ g) x ∈ L.lit c z)
    {a : V ⟶ locus (L.cape p k σ Unit)} {b : V ⟶ B}
    (sq : IsPullback a b (locus.incl _) g)
    {j : D ⟶ V} (jd : j ≫ b = d) :
    (EO.op (L.petal p k σ (bounded.act (c.decorate p k u) z.atom))).base sq =
      ((L.stained c u).base eye).post j jd := by
  let patch := c.patch L.range (L.wrap p k σ) z
  obtain ⟨s,w,rfl⟩ := patch.lift (by rw [Category.assoc,← eye.w]) hit
  let μ := c.chromaSeal L.range (L.wrap p k σ) z
  have sel : IsPullback s d μ g := by
    refine .mk' w (fun _ _ _ u => eye.hom_ext (by rw [← Category.assoc,u,Category.assoc])) ?_
    intro _ a b v
    obtain ⟨t,_,td⟩ := eye.exists_lift (a ≫ c.look L.range z) b
      (by rw [Category.assoc,← patch.eqn,← Category.assoc,v,Category.assoc])
    have : Mono μ := patch.closed.mono
    exact ⟨t,by rw [← cancel_mono μ,v,Category.assoc,w,← Category.assoc,td],td⟩
  rw [op_petal, Mosaic.DecorateLaw.stitch c L.range z]
  exact palette.Wrap.focus_cross _ (L.spine_brep ..)
    (locus.proper (L.closed_cape ..)).rep (L.embark ..) (c.closedGlance ..).bproper
    ((c.finite_look L.range z).affine.bsmooth_etale patch.etale).flat (Locally.etale_diag patch.etale)
    _ _ patch.eye.bproper.rep eye sel sq jd

end OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
