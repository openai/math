module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.TracePlot

/-!
# Tracking the special-fibre ratio through a shiny link
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

namespace GlideIso

open QC
variable {k : Type} [CommRing k] {X Y Z : Space k}
  {G : GD X}

def Path (a : Y ⟶ G.arr) (x y : Y ⟶ X) : Prop :=
  ∀ ⦃A⦄ (p : Y A), G.Edge (a.app p) (x.app p) (y.app p)

variable {a : Y ⟶ G.arr} {x y : Y ⟶ X}

def hom (F : EQC G) (h : Path a x y) :
    (pull x).obj F.val ⟶ (pull y).obj F.val :=
  QC.Hom.mk' (fun p => F.act (h p)) fun {A B p q} φ e v =>
    (F.map_act φ (h p) (h q)
      (by rw [← x.naturality, e]) (by rw [← y.naturality, e])
      (by rw [← a.naturality, e]) v).symm

instance (F : EQC G) (h : Path a x y) : IsIso (hom F h) :=
  QC.isIso_of_app_bijective _ fun _ p => F.act_bij (h p)

def go (F : EQC G) (h : Path a x y) := asIso (hom F h)

lemma go_pull (F : EQC G) (h : Path a x y)
    {v : Z ⟶ Y} {u w : Z ⟶ X} (e : u = v ≫ x) (e' : w = v ≫ y)
    {b : Z ⟶ G.arr} (j : Path b u w) (m : v ≫ a = b) :
    pullEq e F.val ≪≫ (pull v).mapIso (go F h) ≪≫ pullEq e'.symm F.val =
      go F j := by
  subst u; subst w; subst b
  apply Iso.ext
  rfl

lemma inv (F : EQC G) {s} (hs : F.Inv s) (h : Path a x y) :
    (s.pull x).map (go F h).hom = s.pull y :=
  Sec.ext fun _ p => hs (h p)

lemma stamp (D : EStamp G) (h : Path a x y) :
    (go D.L.sheaf h).hom ≫ (pull y).map D.stamp.e =
      (pull x).map D.stamp.e :=
  QC.hom_ext fun _ p v => D.e.app_act (h p) v

lemma crossing (G : GD X) : Path (𝟙 G.arr) G.src G.tgt :=
  fun _ _ => ⟨rfl, rfl⟩

lemma of_inv (F : EQC G) (s : F.val.Sec)
    (h : (s.pull G.src).map (go F (crossing G)).hom = s.pull G.tgt) :
    F.Inv s := by
  rintro _ _ _ e ⟨rfl, rfl⟩
  exact congrArg (·.eval e) h

lemma pushPath {H : GD Z} {f : Z ⟶ X} (g : H.Map G f) :
    Path g.arr (H.src ≫ f) (H.tgt ≫ f) :=
  fun _ p => ⟨g.src p, g.tgt p⟩

lemma go_pull_map (F : EQC G) (h : Path a x y)
    {H : GD Z} {f : Z ⟶ X} (g : H.Map G f)
    {v : H.arr ⟶ Y} (e : H.src ≫ f = v ≫ x) (e' : H.tgt ≫ f = v ≫ y)
    (m : v ≫ a = g.arr) :
    pullEq e F.val ≪≫ (pull v).mapIso (go F h) ≪≫ pullEq e'.symm F.val =
      go ((EQC.pull g).obj F) (crossing H) := by
  rw [go_pull _ _ e e' (pushPath g) m]
  apply Iso.ext
  rfl

lemma tensor_go (F F' : EQC G) (h : Path a x y) :
    tensorIso (go F h) (go F' h) = go (F.tensor F') h := by
  apply Iso.ext
  rfl

end GlideIso

open GlideIso

variable {ι : Type} {M : Farm O} {N : Farm P}

structure Lantern (M : Farm O) (ι : Type) where
  L : ι → ELine M.special.gd
  s : ∀ i, (L i).val.sheaf.Sec
  inv (i) : (L i).sheaf.Inv (s i)

namespace Lantern

variable (p : Lantern M ι)

abbrev bare (i) := (p.L i).val
abbrev Arrow := Tiny.Edge (seed M) M.spIncl p.bare p.s

variable [ChartedAPI R.k] (m : M.Climate)

omit [ChartedAPI R.k] in
lemma trackPath {L} (a : Track M L) : Path a.arr a.src a.dst := fun _ _ => ⟨rfl, rfl⟩

def dart (m : M.Climate) {L} (a : Track M L) : p.Arrow where
  U := L.space
  f := L.src
  g := L.dst
  fg := seed_test a.test
  V := panel M L
  v := pb.fst _ _
  hv := panel_center m a.test
  F := a.src
  G := a.dst
  sf := a.src_eq
  sg := a.dst_eq
  e i := go (p.L i).sheaf (trackPath a)
  eq i := GlideIso.inv _ (p.inv i) _

variable (f : N.Map M)

abbrev left := N.special.gd.src ≫ f.special.map
abbrev right := N.special.gd.tgt ≫ f.special.map

omit [ChartedAPI R.k] in
lemma gd_tgt : f.gdMap.arr ≫ M.gd.tgt = N.gd.tgt ≫ f.map := by
  ext; exact f.gdMap.tgt _

def canvas : N.special.gd.arr ⟶ panel M M.arrow :=
  pb.lift (N.gdSp.arr ≫ f.gdMap.arr) (left f) (by
    change _ ≫ M.gd.src = (N.special.gd.src ≫ f.special.map) ≫ M.spIncl
    rw [Category.assoc, f.gdMap.square_src, ← Category.assoc, N.gdSp.square_src,
      Category.assoc, ← f.comm, ← Category.assoc])

variable {a : Track M M.arrow} (s : Shine a)
include s

omit [ChartedAPI R.k] in
lemma canvas_arr : canvas f ≫ a.arr = f.special.gdMap.arr :=
  s _ _ (f.comm_arr.trans rfl)

omit [ChartedAPI R.k] in
lemma canvas_src : left f = canvas f ≫ a.src := by
  rw [Track.src, ← Category.assoc, canvas_arr f s, f.special.gdMap.square_src]

omit [ChartedAPI R.k] in
lemma canvas_dst : right f = canvas f ≫ a.dst := by
  rw [Track.dst, ← Category.assoc, canvas_arr f s]
  ext; exact (f.special.gdMap.tgt _).symm

omit s [ChartedAPI R.k] in
lemma dense (n : N.Climate) :
    Dense ((seed M).pull (f.gdMap.arr ≫ M.gd.src)).good := by
  rw [f.gdMap.square_src, QIdeal.good_pull, ptMap_comp']
  change Dense (ptMap N.gd.src ⁻¹' (ptMap f.map ⁻¹' (seed M).vanishing)ᶜ)
  rw [seed_vanishing, param_center]
  exact n.dense.preimage (n.fresh.toAiry.arr n.charted).2

omit s

def diagram (m : M.Climate) (n : N.Climate)
    (D : EStamp N.gd) (s : Shine a) :
    Tiny.Pair (p.dart m a) f.map D.stamp N.spIncl f.special.map where
  S := N.gd.arr
  charted := (n.fresh.toAiry.arr n.charted).1
  u := f.gdMap.arr
  dense := dense f n
  a := N.gd.src
  b := N.gd.tgt
  ah := f.gdMap.square_src.symm
  bh := (gd_tgt f).symm
  α := go D.L.sheaf (crossing N.gd)
  fac := stamp D _
  T := N.special.gd.arr
  i := N.gdSp.arr
  u' := canvas f
  sq := rfl
  A := N.special.gd.src
  B := N.special.gd.tgt
  Aw := N.gdSp.square_src.symm
  Bw := by ext; exact (N.gdSp.tgt _).symm
  AH := canvas_src f s
  BH := canvas_dst f s

variable (n : N.Climate) (D : EStamp N.gd)

abbrev twist (i : ι) : ELine N.special.gd :=
  ((p.L i).pull f.special.gdMap).mul (D.L.pull N.gdSp)

include s

lemma diagram_iso (i) :
    (p.diagram f m n D s).iso i = go (p.twist f D i).sheaf (crossing N.special.gd) := by
  have e := go_pull_map (p.L i).sheaf (trackPath a)
    f.special.gdMap (canvas_src f s) (canvas_dst f s) (canvas_arr f s)
  have u : N.special.gd.tgt ≫ N.spIncl = N.gdSp.arr ≫ N.gd.tgt := by
    ext; exact (N.gdSp.tgt _).symm
  have e' := go_pull_map D.L.sheaf (crossing N.gd)
    N.gdSp N.gdSp.square_src.symm u (Category.comp_id _)
  exact (congrArg₂ QC.tensorIso e e').trans (tensor_go _ _ _)

include n

lemma residue_inv {Φ : Set p.Arrow} (h : p.dart m a ∈ Φ)
    (r : Tiny.Residue Φ f.map D.stamp N.spIncl f.special.map) (i) :
    (p.twist f D i).sheaf.Inv (r.r i) := by
  apply of_inv
  have e := r.eq h (p.diagram f m n D s) i
  rw [diagram_iso] at e
  exact e

end Lantern

/-- Data emerging from a simultaneous tiny refinement. -/
structure Spark (p : Lantern M ι) (f : N.Map M) (D : EStamp N.gd) where
  c : D.stamp.L.sheaf.Sec
  r : ∀ i, (p.twist f D i).val.sheaf.Sec
  degree : ℕ
  positive : 0 < degree
  pow {A} (x : N.space A) :
    ((c.map D.stamp.e).eval x : A) ^ degree =
      N.param.val x ^ (f.layer.e : ℕ)
  inv (i) : (p.twist f D i).sheaf.Inv (r i)
  good (i) {x} : ptMap f.special.map x ∉ (p.s i).zeroSet ↔
    ptMap N.spIncl x ∉ D.stamp.sec.zeroSet ∧ x ∉ (r i).zeroSet
  cover (x : N.special.space.Pt) :
    ptMap N.spIncl x ∉ c.zeroSet ∨ ∃ i, x ∉ (r i).zeroSet

variable [ChartedAPI R.k] {p : Lantern M ι}
variable (m : M.Climate) {Φ : Set p.Arrow}
variable {n : ℕ} {j : (QC.unit M.space).Sec} {J : QIdeal M.space}
variable (t : Tiny.Clip (t := M.param.sec) Φ n j J)
include t

omit [ChartedAPI R.k] in
lemma clip_weed : Weed M.job J := by
  refine ⟨t.fg, ?_⟩
  apply Set.Subset.trans _ (QIdeal.good_mono t.le)
  change M.param.sec.zeroSetᶜ ⊆ (QIdeal.spanOne j).vanishingᶜ
  rw [t.small_vanishing, seed_vanishing]

lemma clip_spark {a : Track M M.arrow} (s : Shine a) (h : p.dart m a ∈ Φ)
    (c : N.Climate) {f : N.Map M} {D : EStamp N.gd}
    (d : Prize f J D) : Nonempty (Spark p f D) := by
  have z : (M.param.sec.pull f.map).zeroSet = N.param.sec.zeroSet :=
    (QC.Sec.zeroSet_pull ..).trans (param_center f)
  obtain ⟨r⟩ := t.ratio (z.symm ▸ c.dense) (z.symm ▸ center c) f.comm d.ideal
  refine ⟨⟨r.c, r.r, ringChar R.k ^ n, ?_, ?_,
    p.residue_inv m f s c D h r.toResidue, r.good, r.cover⟩⟩
  · rw [ringChar.eq _ R.p]
    exact pow_pos (Fact.out (p := R.p.Prime)).pos _
  · intro A x
    rw [r.fac, ← f.param_eq]
    exact t.pow _

omit t

variable [ClimateAPI S] [StampAPI] [RakeAPI R.toGround] [TinyAPI R.k]

lemma illuminate [Finite ι] {B : Bunker S} (h : B.Harvest) (i : B.I)
    (p : Lantern (B.M i) ι) :
    ∃ j, ∃ f : (B.M j).Map (B.M i), f.transplant ∈ B.moves i j ∧
      ∃ I D, Prize f I D ∧ Nonempty (Spark p f D) := by
  obtain ⟨s, hs, ht, k⟩ := exchange h i
  have m := h.climate i
  let tr (L : s) := Classical.choice (tracks m (ht _ L.2))
  let dart (L : s) := p.dart m (tr L)
  obtain ⟨a, u⟩ := shines m
  have : Finite s := hs
  obtain ⟨_, _, J, t⟩ := (TinyAPI.clip (center m)
    ((Set.finite_range dart).insert (p.dart m a))).exists
  obtain ⟨j, f, hf, D, d⟩ := k (clip_weed t) fun L hl =>
    t.eq (E := dart ⟨L, hl⟩) (.inr ⟨_, rfl⟩)
  exact ⟨j, f, hf, J, D, d, clip_spark m t u (.inl rfl) (h.climate j) d⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
