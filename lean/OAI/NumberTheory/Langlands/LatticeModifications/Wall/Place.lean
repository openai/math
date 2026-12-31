module

import OAI.NumberTheory.Langlands.AG.Reduced
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Airlock
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ArrowGeom
import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.CoreAffine
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Regular affine tests over the Burner and their geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Model

variable {R : Roster} {S : Shape R} {T : Trait S} {O : Layer S}
  {M : Model O T} {U : Space R.k}

variable [ChartedAPI R.k] (hm : M.Valid)
  {f : U ⟶ M.space} (hu : Charted U) (hf : IsOpenMap (ptMap f))

lemma roof_perfect (R : Roster) {U : Space R.k} [ChartedAPI R.k]
    (hu : Charted U) {B} {x : U B} (hx : IsChart x) : PerfectRing B R.p := by
  have := hu.isPerfect R.p
  exact Chart.perfectRing R.p ⟨_, _, hx⟩

include hu hf hm

open PrimeSpectrum in
lemma Valid.roof_regular {B} {x : U B} (hx : IsChart x) :
    IsRegular (M.param.val (f.app x)) := by
  -- As in QIdeal.isRegular_dense
  have := hx.isReduced hu.reduced
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro a ha
  suffices basicOpen a = ⊥ from ((basicOpen_eq_bot_iff _).mp this).eq_zero
  by_contra hn
  have hd := hm.dense.preimage hf
  obtain ⟨p,hpa,hp⟩ := (hd.preimage hx.point_isOpenEmbedding.isOpenMap).inter_open_nonempty
    _ (basicOpen a).isOpen ((basicOpen a).ne_bot_iff_nonempty.mp hn)
  have ht : M.param.val (f.app x) ∈ p.asIdeal :=
    (p.isPrime.mem_or_mem (ha ▸ p.asIdeal.zero_mem : a * _ ∈ p.asIdeal)).resolve_left hpa
  change ptMap f (point x p) ∈ M.generic at hp
  rw [M.generic_eq, ptMap_point, ← point_toResidue] at hp
  apply hp
  refine M.param.sec.mem_zeroSet ?_ _
  rw [← M.param.sec.naturality (toResidue p) rfl]
  have ht' : M.param.val (f.app x) ∈ (primeMap (toResidue p) ⊥).asIdeal :=
    (primeMap_toResidue p ⊥).symm ▸ ht
  exact ht'

lemma Valid.roof_regular_t {B} {x : U B} (hx : IsChart x) :
    IsRegular (show R.Coord B from M.flexBase.app (f.app x)) := by
  have := roof_perfect R hu hx
  have hr := hm.roof_regular hu hf hx
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right] at hr ⊢
  intro a ha
  let g := core.proj R.p B
  apply (ConcreteCategory.bijective_of_isIso g).injective
  rw [show g 0 = 0 from map_zero g.hom]
  apply hr
  change g.hom _ * g.hom _ = _
  exact (map_mul g.hom a _).symm.trans ((congrArg g.hom ha).trans (map_zero _))

lemma Valid.roof_universal (ha : IsAffine U) :
    ∃ (B : R.Alg) (x : U B), PerfectRing B R.p ∧ IsRegular (M.param.val (f.app x)) ∧
      IsRegular (show R.Coord B from M.flexBase.app (f.app x)) ∧
      ∀ ⦃C⦄ (y : U C), ∃ g : B ⟶ C, U.map g x = y := by
  obtain ⟨B, ⟨e⟩⟩ := ha
  let x := e.hom.app (𝟙 B)
  have hx : IsChart x := by
    show OpenImm (ofPoint x)
    have he : ofPoint x = e.hom := by
      ext C g
      change U.map g (e.hom.app (𝟙 B)) = _
      erw [← e.hom.naturality]
      exact congrArg e.hom.app (Category.id_comp g)
    rw [he]
    exact OpenImm.of_isIso _
  refine ⟨_, x, roof_perfect R hu hx, hm.roof_regular hu hf hx, hm.roof_regular_t hu hf hx, ?_⟩
  intro C y
  let g : B ⟶ C := e.inv.app y
  refine ⟨g, ?_⟩
  change U.map g (e.hom.app (𝟙 B)) = _
  erw [← e.hom.naturality]
  change e.hom.app (𝟙 B ≫ g) = _
  rw [Category.id_comp]
  exact congrArg (·.app y) e.inv_hom_id

end Model

namespace Shape.Rattle

variable {k : Type} [Field k] {X Y Z W : Space k}

/-- Like airy, for any map of spaces. -/
def Blows (f : X ⟶ Y) : Prop :=
  ∀ ⦃V U : Space k⦄ ⦃a : U ⟶ X⦄ ⦃b : U ⟶ V⦄ ⦃c : V ⟶ Y⦄,
    IsPullback a b f c → Charted V → Charted U ∧ IsOpenMap (ptMap b)

variable {f : X ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} {c : Z ⟶ Y}

lemma Fans.base (h : Fans f) (sq : IsPullback a b f c) : Fans b :=
  fun _ _ _ _ _ s => h (s.flip.paste_horiz sq).flip

lemma Fans.op (h : Fans f) : IsOpenMap (ptMap f) := h (.id_vert _)

lemma Fans.blows [ChartedAPI k] (h : Fans f) (hx : Charted X) (hy : Charted Y) :
    Blows f := fun _ _ _ _ _ s hv => ⟨ChartedAPI.Charted_pullback hx hv hy s, h s.flip⟩

lemma Blows.base (h : Blows f) (sq : IsPullback a b f c) : Blows b :=
  fun _ _ _ _ _ s => h (s.paste_horiz sq)

lemma Blows.on (h : Blows f) (hy : Charted Y) :
    Charted X ∧ IsOpenMap (ptMap f) := h (.id_horiz _) hy

lemma Blows.comp {g : Y ⟶ Z} (hf : Blows f) (hg : Blows g) : Blows (f ≫ g) := by
  intro V U a b c sq hv
  let t := pb.isPullback g c
  obtain ⟨hc,hg⟩ := hg t hv
  obtain ⟨hu,hf⟩ := hf (sq.of_bot' t) hc
  refine ⟨hu, ?_⟩
  have hh {l : U ⟶ pb g c} (h : IsOpenMap (ptMap l)) (e : l ≫ pb.snd _ _ = b) :
      IsOpenMap (ptMap b) := by
    rw [← e, show ptMap (l ≫ pb.snd _ _) = ptMap (pb.snd g c) ∘ ptMap l
      from funext (ptMap_comp _ _)]
    exact hg.comp h
  exact hh hf (t.lift_snd ..)

/-- Arrow test, also *between* charts. -/
def Duet (G : GD Z) (f : X ⟶ Z) (g : Y ⟶ Z) : Space k :=
  pb (pb.fst G.src f ≫ G.tgt) g

namespace Duet

variable (G : GD Z) (f : X ⟶ Z) (g : Y ⟶ Z)

def first : Duet G f g ⟶ X := pb.fst .. ≫ pb.snd ..
def second : Duet G f g ⟶ Y := pb.snd ..
def edge : Duet G f g ⟶ G.arr := pb.fst .. ≫ pb.fst ..
def over : Duet G f g ⟶ Z := first G f g ≫ f

variable {A : CommAlgCat.{0} k}

lemma spans (d : Duet G f g A) :
    G.src.app ((edge G f g).app d) = f.app ((first G f g).app d) ∧
    G.tgt.app ((edge G f g).app d) = g.app ((second G f g).app d) :=
  ⟨d.val.1.2,d.2⟩

def build (x : X A) (y : Y A) (a : G.arr A) (ha : G.src.app a = f.app x)
    (hb : G.tgt.app a = g.app y) :
    Duet G f g A := ⟨(⟨(a,x),ha⟩,y),hb⟩

lemma affine (hz : Separated (toPt Z)) (hx : IsAffine X) (hy : IsAffine Y)
    (ha : Affine G.src) : IsAffine (Duet G f g) := by
  have hg : Affine g := (hy.affine .pt _).of_comp hz
  exact (hg.base (pb.isPullback ..).flip).isAffine ((ha.pb_snd f).isAffine hx)

lemma blows (ha : G.Airy) (hf : Blows f) (hg : Blows g) : Blows (over G f g) := by
  have hs : Blows G.src := fun _ _ _ _ _ s => ha.base s
  exact (((hg.base (pb.isPullback _ g).flip).comp (hs.base (pb.isPullback _ f))).comp hf)

end Duet

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
