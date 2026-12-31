module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Lit
public import OAI.NumberTheory.Langlands.AG.SupOp.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws
import OAI.NumberTheory.Langlands.AG.A.Memo

/-!
# Posing a center

A traffic pose is a palette point over the same first-level chain.
We read off the ink of petal ops after projection from this pose.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open AG Space _root_.CategoryTheory Set MvPolynomial

variable {R : Roster} {S : Shape R} (c : S.Center)
variable {X Y : Space R.k} (L : SlotLevel c.profile.word)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

structure Pose (X : Space R.k) where
  traffic : X ⟶ S.uTrim 1
  wing : X ⟶ palette (L.spine R.p R.k R.σ) Unit
  align : (wing ≫ palette.proj _ _) ≫ returnLeg.path .. = traffic ≫ c.landing

abbrev inkLeg (p : MvPolynomial c.profile.Leg ℚ) := c.a.dye R.p R.k (𝟙 _) p

namespace Pose

variable {c L} (P : Pose c L X) (p : MvPolynomial c.profile.Leg ℚ)

abbrev window := P.wing ≫ palette.proj _ _

abbrev color : A X := aeval (c.hues P.traffic) p

@[simps]
def shift (f : Y ⟶ X) : Pose c L Y where
  traffic := f ≫ P.traffic
  wing := f ≫ P.wing
  align := congrArg (f ≫ ·) P.align

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.pull_hues (g : X ⟶ S.uTrim 1) (f : Y ⟶ X) (i) :
    A.pull f (c.hues g i) = c.hues (f ≫ g) i := (A.pull_comp ..).symm

lemma pull_color (f : Y ⟶ X) : A.pull f (P.color p) = (P.shift f).color p := by
  unfold color
  rw [← AlgHom.comp_apply, comp_aeval, shift_traffic]
  simp_rw [pull_hues]

lemma pull_leg {g : Y ⟶ c.a.eye R.p R.k R.σ L.l} {f : Y ⟶ X}
    (eq : g ≫ c.a.lid .. = f ≫ P.window) :
    A.pull (g ≫ c.a.iris ..) (c.inkLeg p) = A.pull f (P.color p) := by
  rw [inkLeg, Mosaic.pull_dye, Category.comp_id, pull_color]
  unfold Mosaic.dye color
  congr 2
  ext i : 1
  rw [Mosaic.tint, Category.assoc, (c.a.eye_pb ..).w, ← Category.assoc, eq,
    Category.assoc, window, P.align]
  rfl

section
variable {g : Y ⟶ c.a.eye R.p R.k R.σ L.l} {f : Y ⟶ X}

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] in
lemma unroll (eye : IsPullback g f (c.a.lid ..) P.window) :
    IsPullback (g ≫ c.a.iris ..) f (c.a.tileChain ..) (P.traffic ≫ c.landing) := by
  rw [← P.align]
  exact eye.paste_horiz (c.a.eye_pb ..)

omit [Orientation R.k] in
private lemma base_switch {A B : Space R.k} {i : A ⟶ B}
    (x : Op i) {t : Y ⟶ A} {u v : X ⟶ B}
    {sq : IsPullback t f i u} {sq' : IsPullback t f i v}
    (e : u = v) : x.base sq = x.base sq' := by subst e; rfl

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [BMLaws (Space R.k)] [ChowModelAPI R.k]

lemma stain (eye : IsPullback g f (c.a.lid ..) P.window) :
    (L.stained c.a (c.inkLeg p)).base eye =
      Op.scale (P.color p) ((c.a.weft R.p R.k).base (P.unroll eye)) := by
  have cl := (c.a.closedLid R.p R.k R.σ L.l).bproper.rep
  have u : ((A.pull (c.a.iris ..)) (c.inkLeg p)).base (.id_vert g) =
      (P.color p).base (.id_vert f) :=
    (A.pull_comp ..).symm.trans (P.pull_leg p eye.w)
  rw [SlotLevel.stained, Op.thenAs_base _ _ cl (.iso _) eye (.id_vert g)
    (Category.id_comp _), Mosaic.blink, Op.base_base, base_switch (sq' := P.unroll eye) _ P.align, u]
  let x := (c.a.weft R.p R.k).base (P.unroll eye)
  rw [Op.interchange _ x (.iso _) (cl.base eye) (.id_vert f)
      (Category.comp_id _) (Category.id_comp _), Op.base_id]
  rfl

end

variable (z : Postmark R.p R.k R.n R.σ L.a)

omit [Orientation R.k] in
private lemma ink_memo
    [TrayAPI R.p R.k R.n R.E] [Pristine R.p R.k R.n R.E] [PostmarkAPI R.p R.k R.n R.E]
    [ChowModelAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k]
    {x : SupOp (L.cape R.p R.k R.σ Unit)} {r : A X}
    (hit : ∀ t, ptMap P.wing t ∈ L.lit c.a z)
    (localRead : ∀ {Y} (f : Y ⟶ X) (g : Y ⟶ c.a.eye R.p R.k R.σ L.l),
      IsPullback g (𝟙 _) (c.a.lid ..) (P.shift f).window →
      (∀ y, ptMap (P.shift f).wing y ∈ L.lit c.a z) →
      ∀ {a} (sq : IsPullback a (𝟙 _) (locus.incl _) (P.shift f).wing),
        x.base sq = A.pull f r) :
    A.pull P.wing (SupOp.ink x) = r := by
  have patch := c.a.patch L.range (L.wrap ..) z
  have m : ∀ t, ptMap P.window t ∈ range (ptMap (c.a.lid ..)) := by
    intro t
    obtain ⟨b,e⟩ := hit t
    rw [window,ptMap_comp,← e,← ptMap_comp,patch.eqn,ptMap_comp]
    exact mem_range_self _
  apply A.pull_memo R.p patch.eye P.window m
  rw [← A.pull_comp]
  let f := pb.snd (c.a.lid ..) P.window
  have h : ∀ y, ptMap (P.shift f).wing y ∈ L.lit c.a z := by
    intro y; rw [shift_wing,ptMap_comp]; exact hit _
  have eye : IsPullback (pb.fst (c.a.lid ..) P.window) (𝟙 _)
      (c.a.lid ..) (P.shift f).window :=
    .of_vert_isIso_mono ⟨(pb.condition ..).trans (Category.id_comp _).symm⟩
  let a := locus.lift (P.shift f).wing fun y => c.a.chroma_cap _ _ _ (h y)
  have sq : IsPullback a (𝟙 _) (locus.incl _) (P.shift f).wing :=
    .of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  exact (SupOp.pull_ink_lift (L.closed_cape ..) _ x sq).trans (localRead f _ eye h sq)

variable [BMLaws (Space R.k)] [ChowModelAPI R.k] [CycleAPI R.k]
  [FlatBasic R.k] [AffineEtaleAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [MarkerProper R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
  [MarkerAPI R.p R.k R.n R.E] [PostmarkAPI R.p R.k R.n R.E] [Pristine R.p R.k R.n R.E]
  [TrayAPI R.p R.k R.n R.E]

lemma read_answer
    {x : Op (bounded R.p R.k R.σ c.profile.word L.a).toPt}
    (ans : c.a.Answer z x (c.inkLeg p))
    (hit : ∀ t, ptMap P.wing t ∈ L.lit c.a z) :
    A.pull P.wing (SupOp.ink (EO.op (L.petal R.p R.k R.σ x))) = P.color p :=
  P.ink_memo z hit fun _ g eye h _ sq =>
    (L.petal_lit _ _ _ ans eye.w.symm h sq).trans
      (P.pull_leg p (g := g) eye.w)

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.inkScroll (c : S.Center) {r : ℕ}
    (z : Postmark R.p R.k R.n R.σ r) (p : MvPolynomial c.profile.Leg ℚ) :=
  bounded.act (c.a.decorate R.p R.k (c.inkLeg p)) z.atom

variable [Mosaic.DecorateLaw R.p R.k R.n R.E]

lemma read_fixed
    (bearing : c.Bearing)
    (hit : ∀ t, ptMap P.wing t ∈ L.lit c.a z) :
    A.pull P.wing (SupOp.ink (EO.op (L.petal R.p R.k R.σ (c.inkScroll z p)))) =
      c.a.normal (c.hues P.traffic) 0 * P.color p := by
  apply P.ink_memo z hit
  intro Y f g eye h a sq
  rw [inkScroll, L.petal_cross _ _ _ _ eye h sq (Category.id_comp _),
    Op.post_id _ (.iso _), stain, bearing.fixed _ _ ((P.shift f).unroll eye),
    map_mul, pull_color]
  have nr : A.pull f (c.a.normal (c.hues P.traffic) 0) =
      c.a.normal (c.hues (f ≫ P.traffic)) 0 := by
    change (A.pull f).toRingHom _ = _
    rw [Mosaic.map_normal, map_zero,
      show (A.pull f).toRingHom ∘ c.hues P.traffic = _ from funext (pull_hues P.traffic f)]
  rw [nr]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose
