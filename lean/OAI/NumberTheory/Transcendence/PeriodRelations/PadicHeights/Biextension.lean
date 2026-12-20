module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.IntegralFrame
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Parameters

/-!
# The formal biextension splitting

Look at those frames additive in the second variable, on origin
discs over complete rings. There is a unique such choice for fixed
small x, with trivial reduction, when Y is ordinary. From this get
additivity in the first variable too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar Depot

variable {O : Type} [CommRing O] {a b c : Jar (Sp O)}
  {X Y : AGp (Sp O)} {B : Biext X Y}

/-- Integral formal splitting, in raw frame coordinates (additive notation). -/
structure Cloth (B : Biext X Y) (a : Jar (Sp O)) where
  val {b : Jar (Sp O)} (f : a ⟶ b) : Bulb X b → Bulb Y b → Ink b
  moves {b c : Jar (Sp O)} (f : a ⟶ b) (k : b ⟶ c) (x) (y) :
    val (f ≫ k) (relay X k x) (relay Y k y) = Ink.map k.val (val f x y)
  left {b : Jar (Sp O)} (f : a ⟶ b) (x x') (y) :
    val f (x+x') y = B.l x.val x'.val y.val + val f x y + val f x' y
  right {b : Jar (Sp O)} (f : a ⟶ b) (x) (y y') :
    val f x (y+y') = B.r x.val y.val y'.val + val f x y + val f x y'

namespace Cloth

variable (M : Cloth B a)

@[simp] lemma zero_left (f : a ⟶ b) (y) : M.val f 0 y = 0 := by
  simpa using (M.left f 0 0 y).symm

@[simp] lemma zero_right (f : a ⟶ b) (x) : M.val f x 0 = 0 := by
  simpa using (M.right f x 0 0).symm

def res (f : a ⟶ b) : Cloth B b where
  val i := M.val (f ≫ i)
  moves i k x y := M.moves (f ≫ i) k x y
  left _ := M.left _
  right _ := M.right _

def flip : Cloth B.flip a where
  val f y x := M.val f x y
  moves f k y x := M.moves f k x y
  left f y y' x := M.right f x y y'
  right f y x x' := M.left f x x' y

end Cloth

lemma Jar.Bleach.relay_zero {S : Scheme.{0}} {X : AGp S} {a b : Jar S} {f : a ⟶ b}
    (hf : Bleach f) (x : Bulb X a) : relay X f x = 0 := by
  obtain ⟨l,rfl⟩ := hf.factor
  have e : relay X a.tip x = 0 := Subtype.ext x.property
  rw [relay_comp,e,map_zero]

/-- Splitting for fixed small x. -/
structure Lace (B : Biext X Y) (x : Bulb X a) where
  val {b : Jar (Sp O)} (f : a ⟶ b) : Bulb Y b → Ink b
  moves {b c : Jar (Sp O)} (f : a ⟶ b) (k : b ⟶ c) y :
    val (f ≫ k) (relay Y k y) = Ink.map k.val (val f y)
  right {b : Jar (Sp O)} (f : a ⟶ b) (y y') :
    val f (y+y') = B.r (relay X f x).val y.val y'.val + val f y + val f y'
  bleach {b : Jar (Sp O)} (f : a ⟶ b) : Bleach f → ∀ y, val f y = 0

def Cloth.lace (M : Cloth B a) (x : Bulb X a) : Lace B x where
  val f := M.val f (relay X f x)
  moves f k y := by rw [relay_comp,M.moves]
  right f := M.right _ _
  bleach f h y := by rw [h.relay_zero,M.zero_left]

namespace Lace

variable {x x' : Bulb X a}

def res (L : Lace B x) (f : a ⟶ b) : Lace B (relay X f x) where
  val i := L.val (f ≫ i)
  moves i k := L.moves (f ≫ i) k
  right i y y' := by rw [L.right,relay_comp]
  bleach i h := L.bleach _ (h.left _)

def add (L : Lace B x) (L' : Lace B x') : Lace B (x+x') where
  val f y := B.l (relay X f x).val (relay X f x').val y.val + L.val f y + L'.val f y
  moves f k y := by
    rw [L.moves,L'.moves,map_add,map_add,relay_comp,relay_comp,
        ← B.local_l k.val k.along]
    rfl
  right f y y' := by
    rw [L.right,L'.right,map_add]
    simp only [AddSubgroup.coe_add]
    have h := B.quad (relay X f x).val (relay X f x').val y.val y'.val
    rw [← eq_sub_iff_add_eq,← eq_sub_iff_add_eq] at h
    rw [h]
    abel
  bleach f h y := by rw [L.bleach f h,L'.bleach f h,h.relay_zero]; simp

lemma extInk (h : Elastic Y a) (d : ∀ {b : Jar (Sp O)}, (a ⟶ b) → Bulb Y b → Ink b)
    (adm : ∀ ⦃b : Jar (Sp O)⦄ (f : a ⟶ b) y y', d f (y+y') = d f y + d f y')
    (mov : ∀ ⦃b c : Jar (Sp O)⦄ (f : a ⟶ b) (g : b ⟶ c) y,
      d (f ≫ g) (relay Y g y) = Ink.map g.val (d f y))
    (bl : ∀ ⦃b : Jar (Sp O)⦄ (f : a ⟶ b), Bleach f → ∀ y, d f y = 0)
    (f : a ⟶ b) (y) : d f y = 0 := by
  let G : Glyph a Y (GmGroup O) := {
    send {b} f y := ⟨(Ink.toric b.s).symm (d f y), by
      change (GmGroup O).map b.tip.val b.tip.along _ = 0
      rw [Ink.map_toric_symm,← mov,bl _ ((bleach_tip _).left _),map_zero]⟩
    moves f g y := Subtype.ext (by
      rw [val_relay,pour]
      simp only [Ink.map_toric_symm,mov]) }
  have hG : G.Adds := fun _ f y y' => Subtype.ext (by simp [G,adm f])
  let z : Glyph a Y (GmGroup O) := ⟨fun _ _ => 0,fun _ _ _ => map_zero _⟩
  have hz : z.Adds := fun _ _ _ _ => (zero_add _).symm
  have := Skein.smooth_torus O
  have e : G = z := (h.stiff _).eq hG hz (by
    ext1 b f y
    exact Subtype.ext (by
      change (Ink.toric b.s).symm (d (a.tip ≫ f) y) = 0
      rw [bl _ ((bleach_tip a).right f),map_zero]))
  have hd : (Ink.toric b.s).symm (d f y) = 0 :=
    congrArg (fun k => (k.send f y).val) e
  simpa using hd

lemma unique (h : Elastic Y a) (L L' : Lace B x) (f : a ⟶ b) (y) :
    L.val f y = L'.val f y :=
  sub_eq_zero.mp (extInk h (fun f y => L.val f y - L'.val f y)
    (by intros; rw [L.right,L'.right]; abel)
    (by intros; rw [L.moves,L'.moves,map_sub])
    (fun _ f hf y => by rw [L.bleach f hf,L'.bleach f hf,sub_self]) f y)

end Lace

lemma Cloth.unique (h : Elastic Y a) (M N : Cloth B a) (f : a ⟶ b) (x y) :
    M.val f x y = N.val f x y := by
  simpa [lace,res] using Lace.unique (h.res f) ((M.res f).lace x) ((N.res f).lace x) (𝟙 b) y

namespace Depot.Skein

variable {x : X.ratPt} (D : Skein B x)

lemma in_disc (y : Bulb Y a) (z : Ink a)
    (hz : Ink.map a.tip.val z = 0) : D.pt y.val z ∈ cap D.G a := by
  have := pour_local a.tip
  change D.G.map a.tip.val a.tip.along _ = 0
  apply D.ext_pt
  · simpa using (show Y.map a.tip.val a.tip.along y.val = 0 from y.property)
  · rw [D.ink_local,ink_pt,hz,ink_zero]

/-- The trivial section over stages where x vanishes.
(The same formula works as a section of sets even otherwise.) -/
def bare : Glyph a Y D.G where
  send _ y := ⟨D.pt y.val 0,D.in_disc y 0 (map_zero _)⟩
  moves f g y := Subtype.ext (by
    rw [val_relay,pour]
    exact D.ext_pt (by simp [val_relay,pour]) (by rw [D.ink_local]; simp))

lemma adds_bare (hx : X.ratMap a.s x = 0) : (D.bare (a := a)).Adds := by
  intro b f y y'
  have h : X.ratMap b.s x = 0 := by rw [← map_ratMap f.val f.along, hx,map_zero]
  exact Subtype.ext (D.ext_pt (by simp [bare]) (by simp [bare,ink_add,h]))

lemma lace_exists [IsLocallyNoetherian (Sp O)] [Smooth Y.alg.π]
    (h : Elastic Y a) (z : Bulb X a) (hz : z.val = X.ratMap a.s x) :
    ∃ (L : Lace B z) (g : Glyph a Y D.G), g.Adds ∧
      ∀ ⦃b : Jar (Sp O)⦄ (f : a ⟶ b) y,
        D.p.pt b.s (g.send f y).val = y.val ∧ D.ink (g.send f y).val = L.val f y := by
  have := D.smooth
  have hz' {b : Jar (Sp O)} (f : a ⟶ b) :
      (relay X f z).val = X.ratMap b.s x := by rw [val_relay,pour,hz,map_ratMap]
  obtain ⟨g,hg,e⟩ := (h.stiff _).lift (D.adds_bare (by
    rw [← hz' a.tip,(bleach_tip a).relay_zero]; rfl))
  have gp : (Glyph.ofHom a D.p).comp g = Glyph.id a Y :=
    (h.stiff _).eq ((Glyph.adds_ofHom _).comp hg) Glyph.adds_id (by
      ext1 b f y
      change lamp D.p b ((g.res _).send f y) = y
      rw [e]; exact Subtype.ext (p_pt ..))
  have hp {b : Jar (Sp O)} (f : a ⟶ b) y : D.p.pt b.s (g.send f y).val = y.val :=
    congrArg (fun k => (k.send f y).val) gp
  let L : Lace B z := {
    val f y := D.ink (g.send f y).val
    moves := by intros; rw [← g.moves,val_relay,pour,D.ink_local]
    right := by intros; rw [hg,AddSubgroup.coe_add,D.ink_add,hp,hp,hz']
    bleach := by
      intro b f hf y
      obtain ⟨l,rfl⟩ := hf.factor
      rw [← Glyph.send_res,e]
      exact ink_pt .. }
  exact ⟨L,g,hg,fun _ f y => ⟨hp f y,rfl⟩⟩

lemma exists_section [IsLocallyNoetherian (Sp O)] [Smooth Y.alg.π]
    (h : Elastic Y a) (M : Cloth B a)
    (z : Bulb X a) (hz : z.val = X.ratMap a.s x) :
    ∃ g : Glyph a Y D.G, g.Adds ∧
      ∀ ⦃b : Jar (Sp O)⦄ (f : a ⟶ b) y,
        D.p.pt b.s (g.send f y).val = y.val ∧
        D.ink (g.send f y).val = M.val f (relay X f z) y :=
  let ⟨L,g,hg,k⟩ := D.lace_exists h z hz
  ⟨g,hg,fun _ f y => ⟨(k f y).1,(k f y).2.trans (Lace.unique h L (M.lace z) f y)⟩⟩

end Depot.Skein

namespace Lace

variable {O' : Type} [CommRing O'] {X' Y' : AGp (Sp O')}
  {u : Sp O' ⟶ Sp O} {t : (Sp O').pt a}
  {α : Cart u X' X} {β : Cart u Y' Y}

/-- Reading a Lace over the lifted stage. -/
def along (e : u.pt t = a.s) {z : Bulb X' (a.withPt t)} (L : Lace (B.base α β) z) :
    Lace B (swapCap α (a.withPt t) e z) where
  val f y := L.val (roof t f) ((PairCap.back β e).go f y)
  moves f g y := by
    rw [PairCap.moves,← roof_wall t f g,L.moves]
    rfl
  right f y y' := by
    rw [map_add,L.right,Biext.base_r _ _ _ (hut_pull e f)]
    have m (y) : β.pt (hut_pull e f) ((PairCap.back β e).go f y).val = y.val :=
      congrArg Subtype.val ((swapCap β (hut t f) _).apply_symm_apply y)
    rw [m,m,← swap_val α (hut_pull e f),
      swap_relay α e (hut_pull e f) (roof t f) f rfl]
  bleach f hf _ := L.bleach (roof t f) hf _

lemma nonempty_via {X' Y' : AGp (Sp a.R)}
    (α : Cart a.s.hom X' X) (β : Cart a.s.hom Y' Y) [Smooth Y.alg.π]
    (h : Elastic Y a) (x : Bulb X a) : Nonempty (Lace B x) := by
  let t := Sp.pt (.id a.R)
  let a' := a.withPt t
  have e : a.s.hom.pt t = a.s := by
    exact a.s.map_id
  have : Smooth Y'.alg.π := MorphismProperty.of_isPullback β.alg.pb inferInstance
  have h' : Elastic Y' a' :=
    (PairCap.forward (a := a') β e).elastic h
  obtain ⟨z,rfl⟩ := (swapCap α a' e).surjective x
  obtain ⟨D⟩ := skein_exists (B.base α β) z.val
  obtain ⟨L,_⟩ := D.lace_exists h' z (ratMap_id z.val).symm
  exact ⟨L.along e⟩

lemma nonempty [Smooth Y.alg.π] (h : Elastic Y a) (x : Bulb X a) :
    Nonempty (Lace B x) := nonempty_via (X.cart _) (Y.cart _) h x

end Lace

theorem Cloth.nonempty [Smooth Y.alg.π] (B : Biext X Y)
    (h : Elastic Y a) : Nonempty (Cloth B a) := by
  let L {b : Jar (Sp O)} (f : a ⟶ b) (x : Bulb X b) :=
    (Lace.nonempty (B := B) (h.res f) x).some
  exact ⟨{
    val f x y := (L f x).val (𝟙 _) y
    moves := by
      intro b c f g x y
      rw [Lace.unique (h.res (f ≫ g)) _ ((L f x).res g)]
      simpa [Lace.res] using (L f x).moves (𝟙 b) g y
    left := by
      intro b f x x' y
      simpa [Lace.add] using Lace.unique (h.res f) (L f (x+x')) ((L f x).add (L f x')) (𝟙 b) y
    right := by intros; rw [Lace.right,relay_id] }⟩

namespace Cloth

def pull {X' Y' : AGp (Sp O)} (M : Cloth B a) (l : X' ⟶ X) (r : Y' ⟶ Y) :
    Cloth (B.pull l r) a where
  val f x y := M.val f (lamp l _ x) (lamp r _ y)
  moves := by intros; rw [lamp_relay,lamp_relay,M.moves]
  left := by intros; rw [map_add,M.left]; rfl
  right := by intros; rw [map_add,M.right]; rfl

def change {C : Biext X Y} (M : Cloth B a) (g : Gauge B C) : Cloth C a where
  val f x y := M.val f x y + g.val x.val y.val
  moves f k x y := by rw [M.moves,map_add,← g.at_local k.val k.along]; rfl
  left := by intros; rw [M.left,AddSubgroup.coe_add,g.left]; abel
  right := by intros; rw [M.right,AddSubgroup.coe_add,g.right]; abel

variable {O' : Type} [CommRing O'] {X' Y' : AGp (Sp O')} {C : Biext X' Y'}

def base {u : Sp O ⟶ Sp O'} {t : (Sp O').pt a}
    (M : Cloth C (a.withPt t)) (α : Cart u X X') (β : Cart u Y Y')
    (e : u.pt a.s = t) : Cloth (C.base α β) a where
  val f x y := M.val (roof t f) ((PairCap.forward α e).go f x) ((PairCap.forward β e).go f y)
  moves f k x y := by rw [PairCap.moves,PairCap.moves,← roof_wall t f k,M.moves]; rfl
  left f x x' y := by rw [map_add,M.left,Biext.base_l _ _ _ (hut_push e f)]; rfl
  right f x y y' := by rw [map_add,M.right,Biext.base_r _ _ _ (hut_push e f)]; rfl

lemma base_id_val {u : Sp O ⟶ Sp O'} {t : (Sp O').pt a}
    (M : Cloth C (a.withPt t)) (α : Cart u X X') (β : Cart u Y Y')
    (e : u.pt a.s = t) (x y) :
    (M.base α β e).val (𝟙 a) x y = M.val (𝟙 _) (swapCap α a e x) (swapCap β a e y) := by
  let f := roof t (𝟙 a)
  change M.val f (swapCap α a (hut_push e (𝟙 a)) x)
    (swapCap β a (hut_push e (𝟙 a)) y) = _
  have h := M.moves (𝟙 _) f (swapCap α a e x) (swapCap β a e y)
  rw [← swap_relay α e (hut_push e (𝟙 a)) (𝟙 a) f rfl,
      ← swap_relay β e (hut_push e (𝟙 a)) (𝟙 a) f rfl,
      relay_id,relay_id,Category.id_comp] at h
  exact h

end Cloth

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
