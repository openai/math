module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineCode
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Multiplicative group, written additively; also coordinates of frames. -/
def Ink (R : Type) [CommRing R] := Additive Rˣ

instance : AddCommGroup (Ink R) := inferInstanceAs (AddCommGroup (Additive Rˣ))

namespace Ink

def additive : Ink R ≃+ Additive Rˣ := AddEquiv.refl _

def un : Ink R ≃ Rˣ := Additive.toMul

def fromU (u : Rˣ) : Ink R := Additive.ofMul u

@[simp] lemma un_fromU (u : Rˣ) : un (fromU u) = u := rfl
@[simp] lemma fromU_un (x : Ink R) : fromU (un x) = x := rfl

@[simp] lemma un_zero : un (0 : Ink R) = 1 := rfl
@[simp] lemma un_add (x y : Ink R) : un (x + y) = un x * un y := rfl
@[simp] lemma un_neg (x : Ink R) : un (-x) = (un x)⁻¹ := rfl
@[simp] lemma un_sub (x y : Ink R) : un (x - y) = un x / un y := rfl

@[simp] lemma fromU_one : fromU (1 : Rˣ) = 0 := rfl
@[simp] lemma fromU_mul (x y : Rˣ) : fromU (x * y) = fromU x + fromU y := rfl
@[simp] lemma fromU_div (x y : Rˣ) : fromU (x / y) = fromU x - fromU y := rfl

@[simp] lemma un_nsmul (n : ℕ) (x : Ink R) : un (n • x) = un x ^ n := rfl
@[simp] lemma un_zsmul (n : ℤ) (x : Ink R) : un (n • x) = un x ^ n := rfl

def val (x : Ink R) : R := un x

lemma val_injective : Function.Injective (val (R := R)) :=
  Units.val_injective.comp un.injective

@[simp] lemma val_un (x : Ink R) : (un x).val = x.val := rfl

@[simp] lemma val_fromU (u : Rˣ) : (fromU u).val = u.val := rfl

@[simp] lemma val_zero : (0 : Ink R).val = 1 := rfl
@[simp] lemma val_add (x y : Ink R) : (x + y).val = x.val * y.val := rfl

def map (φ : R →+* S) : Ink R →+ Ink S := (Units.map φ).toAdditive

@[simp] lemma map_id (x : Ink R) : map (.id R) x = x := rfl
lemma map_map (φ : R →+* S) (ψ : S →+* T) (x : Ink R) :
    map ψ (map φ x) = map (ψ.comp φ) x := rfl

@[simp] lemma un_map (φ : R →+* S) (x : Ink R) :
    un (map φ x) = Units.map φ (un x) := rfl
@[simp] lemma val_map (φ : R →+* S) (x : Ink R) : (map φ x).val = φ x.val := rfl

lemma map_injective (φ : R →+* S) (i : Function.Injective φ) : Function.Injective (map φ) :=
  fun _ _ h => val_injective (i (congrArg val h))

variable {k : Type} [CommRing k]

def toric (s : (Sp k).pt R) : (GmGroup k).pt s ≃+ Ink R := gmPt s

variable {s : (Sp k).pt R} {t : (Sp k).pt S}

@[simp] lemma un_toric (x : (GmGroup k).pt s) : un (toric s x) = gmUnit x := rfl

@[simp] lemma toric_map (φ : R →+* S) (h : s.map φ = t) (x : (GmGroup k).pt s) :
    toric t ((GmGroup k).map φ h x) = map φ (toric s x) :=
  un.injective (gmUnit_map x φ h)

@[simp] lemma map_toric_symm (φ : R →+* S) (h : s.map φ = t) (x : Ink R) :
    (GmGroup k).map φ h ((toric s).symm x) = (toric t).symm (map φ x) :=
  (toric t).injective (by simp)

@[simp] lemma toric_gmOf (s : (Sp k).pt R) (u : Rˣ) :
    toric s (gmOf s u) = fromU u := un.injective (gmUnit_of s u)

end Ink

variable [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]

section
variable {X Y : Scheme.{0}}

/-- `tr L φ x` is additive shift of frame coordinates. To move a frame
`z` at x along φ: `tr L φ x + Ink.map φ z`. -/
def tr (L : X.Line) (φ : R →+* S) (x : X.pt R) : Ink S :=
  Ink.fromU (L.travel x φ)

@[simp] lemma tr_local (L : X.Line) (φ : R →+* S) [IsLocalHom φ] (x : X.pt R) :
    tr L φ x = 0 := by simp [tr]

lemma tr_comp (L : X.Line) (φ : R →+* S) (ψ : S →+* T) (x : X.pt R) :
    tr L (ψ.comp φ) x = tr L ψ (x.map φ) + Ink.map ψ (tr L φ x) :=
  Ink.un.injective (L.travel_comp x φ ψ)

lemma tr_pull (L : Y.Line) (f : X ⟶ Y) (φ : R →+* S) (x : X.pt R) :
    tr (f.lineMap L) φ x = tr L φ (f.pt x) := by rw [tr,LineBundle.travel_pull,tr]

@[simp] lemma tr_one (φ : R →+* S) (x : X.pt R) : tr 1 φ x = 0 := by simp [tr]

@[simp] lemma tr_mul (L M : X.Line) (φ : R →+* S) (x : X.pt R) :
    tr (L * M) φ x = tr L φ x + tr M φ x := by simp [tr]

@[simp] lemma tr_div (L M : X.Line) (φ : R →+* S) (x : X.pt R) :
    tr (L / M) φ x = tr L φ x - tr M φ x := by simp [tr]

end

variable {k : Type} [CommRing k] {X Y : AGp (Sp k)} {s : (Sp k).pt R} {t : (Sp k).pt S}

abbrev Paper (X Y : AGp (Sp k)) := (X.prod Y).alg.X.Line

def gap (L : Paper X Y) (φ : R →+* S) (x : X.pt s) (y : Y.pt s) : Ink S :=
  tr L φ (pairPt x y).val

structure Axial (L : Paper X Y) : Prop where
  zero_left {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S) (y : Y.pt s) : gap L φ 0 y = 0
  zero_right {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S) (x : X.pt s) : gap L φ x 0 = 0

/-- Laws on an axial line. `l x x' y` is the additive shift on
frame coordinates when adding in X: for coordinates a and b,
obtain `l x x' y + a + b`. The move identity expresses regularity
of this line isomorphism. Likewise `r` for addition in Y. -/
structure BiDraft (X Y : AGp (Sp k)) where
  L : Paper X Y
  ax : Axial L
  l {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} : X.pt s → X.pt s → Y.pt s → Ink R
  origin_l {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} :
    l (0 : X.pt s) 0 0 = 0
  move_l {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t) (x x' : X.pt s) (y : Y.pt s) :
    l (X.map φ h x) (X.map φ h x') (Y.map φ h y) =
      gap L φ (x+x') y - gap L φ x y - gap L φ x' y + Ink.map φ (l x x' y)
  r {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} : X.pt s → Y.pt s → Y.pt s → Ink R
  origin_r {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} :
    r (0 : X.pt s) 0 0 = 0
  move_r {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) (y y' : Y.pt s) :
    r (X.map φ h x) (Y.map φ h y) (Y.map φ h y') =
      gap L φ x (y+y') - gap L φ x y - gap L φ x y' + Ink.map φ (r x y y')

/-- A biextension. -/
structure Biext (X Y : AGp (Sp k)) extends BiDraft X Y where
  l_one {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s) (y : Y.pt s) : l 0 x y = 0
  l_three {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x x' : X.pt s) : l x x' 0 = 0
  r_one {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (y y' : Y.pt s) : r 0 y y' = 0
  r_two {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s) (y : Y.pt s) : r x 0 y = 0
  comm_l {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x x' : X.pt s) (y : Y.pt s) : l x x' y = l x' x y
  comm_r {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s) (y y' : Y.pt s) : r x y y' = r x y' y
  assoc_l {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (a b c : X.pt s) (y : Y.pt s) :
    l (a+b) c y + l a b y = l a (b+c) y + l b c y
  assoc_r {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s) (a b c : Y.pt s) :
    r x (a+b) c + r x a b = r x a (b+c) + r x b c
  quad {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x x' : X.pt s) (y y' : Y.pt s) :
    r (x+x') y y' + l x x' y + l x x' y' =
      l x x' (y+y') + r x y y' + r x' y y'

@[simp] lemma gap_local (L : Paper X Y) (φ : R →+* S) [IsLocalHom φ] (x : X.pt s) (y : Y.pt s) :
    gap L φ x y = 0 := tr_local _ _ _

namespace BiDraft

variable (B : BiDraft X Y)

@[simp] lemma gap_zero_left (φ : R →+* S) (y : Y.pt s) : gap B.L φ 0 y = 0 :=
  B.ax.zero_left φ y
@[simp] lemma gap_zero_right (φ : R →+* S) (x : X.pt s) : gap B.L φ x 0 = 0 :=
  B.ax.zero_right φ x

lemma local_l (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (x x' : X.pt s) (y : Y.pt s) :
    B.l (X.map φ h x) (X.map φ h x') (Y.map φ h y) = Ink.map φ (B.l x x' y) := by
  rw [B.move_l]; simp

lemma local_r (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (x : X.pt s) (y y' : Y.pt s) :
    B.r (X.map φ h x) (Y.map φ h y) (Y.map φ h y') = Ink.map φ (B.r x y y') := by
  rw [B.move_r]; simp

end BiDraft

namespace Biext

attribute [simp] l_one l_three r_one r_two

@[simp] lemma l_two (B : Biext X Y) (x : X.pt s) (y : Y.pt s) : B.l x 0 y = 0 := by
  rw [B.comm_l]; simp

@[simp] lemma r_three (B : Biext X Y) (x : X.pt s) (y : Y.pt s) : B.r x y 0 = 0 := by
  rw [B.comm_r]; simp

end Biext

def switch (X Y : AGp (Sp k)) : X.prod Y ⟶ Y.prod X := pair (snd ..) (fst ..)

omit [IsLocalRing R] in
@[simp] lemma switch_pair (x : X.pt s) (y : Y.pt s) :
    (switch X Y).pt s (pairPt x y) = pairPt y x := by simp [switch]

def flop (L : Paper X Y) : Paper Y X := (switch Y X).alg.hom.lineMap L

lemma tr_gp {Z : AGp (Sp k)} (L : Z.alg.X.Line) (f : X ⟶ Z) (φ : R →+* S) (x : X.pt s) :
    tr (f.alg.hom.lineMap L) φ x.val = tr L φ (f.pt s x).val :=
  by rw [tr_pull,AGp.alg_val]

@[simp] lemma gap_flop (L : Paper X Y) (φ : R →+* S) (y : Y.pt s) (x : X.pt s) :
    gap (flop L) φ y x = gap L φ x y := by rw [gap, flop, tr_gp, switch_pair]; rfl

def BiDraft.turn (B : BiDraft X Y) : BiDraft Y X where
  L := flop B.L
  ax := ⟨by intros; simp, by intros; simp⟩
  l y y' x := B.r x y y'
  r y x x' := B.l x x' y
  origin_l := B.origin_r
  origin_r := B.origin_l
  move_l := by intros; rw [B.move_r]; simp
  move_r := by intros; rw [B.move_l]; simp

namespace Biext

def flip (B : Biext X Y) : Biext Y X where
  toBiDraft := B.turn
  l_one y x := B.r_two x y
  l_three y y' := B.r_one y y'
  r_one := B.l_three
  r_two y x := B.l_one x y
  comm_l y y' x := B.comm_r x y y'
  comm_r y x x' := B.comm_l x x' y
  assoc_l a b c x := B.assoc_r x a b c
  assoc_r y a b c := B.assoc_l a b c y
  quad y y' x x' := (B.quad x x' y y').symm

@[simp] lemma flip_l (B : Biext X Y) (y y' : Y.pt s) (x : X.pt s) :
    B.flip.l y y' x = B.r x y y' := rfl
@[simp] lemma flip_r (B : Biext X Y) (y : Y.pt s) (x x' : X.pt s) :
    B.flip.r y x x' = B.l x x' y := rfl
@[simp] lemma flip_L (B : Biext X Y) : B.flip.L = flop B.L := rfl

end Biext

section
variable {X' Y' : AGp (Sp k)}

def fetch (L : Paper X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Paper X Y :=
  (prodMap f g).alg.hom.lineMap L

@[simp] lemma gap_fetch (L : Paper X' Y') (f : X ⟶ X') (g : Y ⟶ Y') (φ : R →+* S)
    (x : X.pt s) (y : Y.pt s) :
    gap (fetch L f g) φ x y = gap L φ (f.pt s x) (g.pt s y) := by
  rw [gap,fetch,tr_gp,gap]
  simp

namespace Biext

def pull (B : Biext X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Biext X Y where
  L := fetch B.L f g
  ax := ⟨by intros; simp, by intros; simp⟩
  l x x' y := B.l (f.pt _ x) (f.pt _ x') (g.pt _ y)
  r x y y' := B.r (f.pt _ x) (g.pt _ y) (g.pt _ y')
  origin_l := by simp
  origin_r := by simp
  move_l := by intros; simp [B.move_l]
  move_r := by intros; simp [B.move_r]
  l_one := by simp
  l_three := by simp
  r_one := by simp
  r_two := by simp
  comm_l _ _ _ := B.comm_l ..
  comm_r _ _ _ := B.comm_r ..
  assoc_l := by intros; simp only [map_add]; apply B.assoc_l
  assoc_r := by intros; simp only [map_add]; apply B.assoc_r
  quad := by intros; simp only [map_add]; apply B.quad

@[simp] lemma pull_l (B : Biext X' Y') (f : X ⟶ X') (g : Y ⟶ Y') (x x' : X.pt s) (y : Y.pt s) :
    (B.pull f g).l x x' y = B.l (f.pt s x) (f.pt s x') (g.pt s y) := rfl
@[simp] lemma pull_r (B : Biext X' Y') (f : X ⟶ X') (g : Y ⟶ Y') (x : X.pt s) (y y' : Y.pt s) :
    (B.pull f g).r x y y' = B.r (f.pt s x) (g.pt s y) (g.pt s y') := rfl
@[simp] lemma pull_L (B : Biext X' Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    (B.pull f g).L = fetch B.L f g := rfl

end Biext
end

section
variable {k' : Type} [CommRing k'] {u : Sp k ⟶ Sp k'} {X' Y' : AGp (Sp k')}
  {s' : (Sp k').pt R} {t' : (Sp k').pt S}

omit [IsLocalRing R] [IsLocalRing S] in
lemma along (u : Sp k ⟶ Sp k') (φ : R →+* S) (h : s.map φ = t) :
    (u.pt s).map φ = u.pt t := by rw [← Scheme.pt.pt_map,h]

def carry (L : Paper X' Y') (a : Cart u X X') (b : Cart u Y Y') : Paper X Y :=
  (a.prod b).alg.hom.lineMap L

lemma gap_carry (L : Paper X' Y') (a : Cart u X X') (b : Cart u Y Y') (e : u.pt s = s')
    (φ : R →+* S) (x : X.pt s) (y : Y.pt s) :
    gap (carry L a b) φ x y = gap L φ (a.pt e x) (b.pt e y) := by
  rw [gap,carry,tr_pull,← Cart.pt_val _ e,Cart.prod_pt,gap]; simp

namespace Biext

def base (B : Biext X' Y') (a : Cart u X X') (b : Cart u Y Y') : Biext X Y where
  L := carry B.L a b
  ax := ⟨by intros; simp [gap_carry _ _ _ rfl], by intros; simp [gap_carry _ _ _ rfl]⟩
  l x x' y := B.l (a.pt rfl x) (a.pt rfl x') (b.pt rfl y)
  r x y y' := B.r (a.pt rfl x) (b.pt rfl y) (b.pt rfl y')
  origin_l := by simp
  origin_r := by simp
  move_l φ h x x' y := by
    simp [gap_carry _ _ _ rfl,Cart.pt_map _ rfl _ φ h (along u φ h),B.move_l]
  move_r φ h x y y' := by
    simp [gap_carry _ _ _ rfl,Cart.pt_map _ rfl _ φ h (along u φ h),B.move_r]
  l_one := by simp
  l_three := by simp
  r_one := by simp
  r_two := by simp
  comm_l _ _ _ := B.comm_l ..
  comm_r _ _ _ := B.comm_r ..
  assoc_l := by intros; simp only [map_add]; apply B.assoc_l
  assoc_r := by intros; simp only [map_add]; apply B.assoc_r
  quad := by intros; simp only [map_add]; apply B.quad

lemma base_l (B : Biext X' Y') (a : Cart u X X') (b : Cart u Y Y') (e : u.pt s = s')
    (x x' : X.pt s) (y : Y.pt s) :
    (B.base a b).l x x' y = B.l (a.pt e x) (a.pt e x') (b.pt e y) := by subst s'; rfl
lemma base_r (B : Biext X' Y') (a : Cart u X X') (b : Cart u Y Y') (e : u.pt s = s')
    (x : X.pt s) (y y' : Y.pt s) :
    (B.base a b).r x y y' = B.r (a.pt e x) (b.pt e y) (b.pt e y') := by subst s'; rfl
@[simp] lemma base_L (B : Biext X' Y') (a : Cart u X X') (b : Cart u Y Y') :
    (B.base a b).L = carry B.L a b := rfl

end Biext
end

/-- Gauge from B to C: map acts on frame coordinates by adding `val`. -/
@[ext] structure Gauge (B C : Biext X Y) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} : X.pt s → Y.pt s → Ink R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) (y : Y.pt s) :
    val (X.map φ h x) (Y.map φ h y) =
      gap C.L φ x y - gap B.L φ x y + Ink.map φ (val x y)
  left {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x x' : X.pt s) (y : Y.pt s) :
    val (x+x') y = C.l x x' y - B.l x x' y + val x y + val x' y
  right {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s) (y y' : Y.pt s) :
    val x (y+y') = C.r x y y' - B.r x y y' + val x y + val x y'

namespace Gauge

variable {B C D : Biext X Y}

@[simp] lemma zero_left (g : Gauge B C) (y : Y.pt s) : g.val 0 y = 0 := by
  simpa using (g.left 0 0 y).symm
@[simp] lemma zero_right (g : Gauge B C) (x : X.pt s) : g.val x 0 = 0 := by
  simpa using (g.right x 0 0).symm

lemma at_local (g : Gauge B C) (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t)
    (x : X.pt s) (y : Y.pt s) :
    g.val (X.map φ h x) (Y.map φ h y) = Ink.map φ (g.val x y) := by
  rw [g.move]; simp

def refl (B : Biext X Y) : Gauge B B where
  val _ _ := 0
  move := by simp
  left := by simp
  right := by simp

def symm (g : Gauge B C) : Gauge C B where
  val x y := -g.val x y
  move := by intros; rw [g.move,map_neg]; abel
  left := by intros; rw [g.left]; abel
  right := by intros; rw [g.right]; abel

def trans (f : Gauge B C) (g : Gauge C D) : Gauge B D where
  val x y := f.val x y + g.val x y
  move := by intros; rw [f.move,g.move,map_add]; abel
  left := by intros; rw [f.left,g.left]; abel
  right := by intros; rw [f.right,g.right]; abel

@[simp] lemma refl_val (x : X.pt s) (y : Y.pt s) : (refl B).val x y = 0 := rfl
@[simp] lemma symm_val (f : Gauge B C) (x : X.pt s) (y : Y.pt s) :
    f.symm.val x y = -f.val x y := rfl
@[simp] lemma trans_val (f : Gauge B C) (g : Gauge C D) (x : X.pt s) (y : Y.pt s) :
    (f.trans g).val x y = f.val x y + g.val x y := rfl

def flip (g : Gauge B C) : Gauge B.flip C.flip where
  val y x := g.val x y
  move := by intros; simp [g.move]
  left y y' x := g.right x y y'
  right y x x' := g.left x x' y

@[simp] lemma flip_val (g : Gauge B C) (y : Y.pt s) (x : X.pt s) :
    g.flip.val y x = g.val x y := rfl

def pull {X' Y' : AGp (Sp k)} (g : Gauge B C) (f : X' ⟶ X) (h : Y' ⟶ Y) :
    Gauge (B.pull f h) (C.pull f h) where
  val x y := g.val (f.pt _ x) (h.pt _ y)
  move := by intros; simp [g.move]
  left := by intros; simp [g.left]
  right := by intros; simp [g.right]

@[simp] lemma pull_val {X' Y' : AGp (Sp k)} (g : Gauge B C) (f : X' ⟶ X) (h : Y' ⟶ Y)
    (x : X'.pt s) (y : Y'.pt s) :
    (g.pull f h).val x y = g.val (f.pt _ x) (h.pt _ y) := rfl

variable {k' : Type} [CommRing k'] {u : Sp k' ⟶ Sp k} {X' Y' : AGp (Sp k')}

def base (g : Gauge B C) (a : Cart u X' X) (b : Cart u Y' Y) :
    Gauge (B.base a b) (C.base a b) where
  val x y := g.val (a.pt rfl x) (b.pt rfl y)
  move φ h x y := by
    simp [gap_carry _ _ _ rfl,Cart.pt_map _ rfl _ φ h (along u φ h),g.move]
  left := by intros; simp [g.left,Biext.base_l _ _ _ rfl]
  right := by intros; simp [g.right,Biext.base_r _ _ _ rfl]

lemma base_val (g : Gauge B C) (a : Cart u X' X) (b : Cart u Y' Y) {s' : (Sp k').pt R}
    (e : u.pt s' = s) (x : X'.pt s') (y : Y'.pt s') :
    (g.base a b).val x y = g.val (a.pt e x) (b.pt e y) := by subst s; rfl

end Gauge

variable [IsLocallyNoetherian (Sp k)]

lemma tr_ext {L M : X.alg.X.Line}
    (h : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S) (x : X.pt s),
      tr L φ x.val = tr M φ x.val) :
    L = M := by
  apply lineCode_injective X.alg
  ext1
  rename_i R S _ _ _ _ s t φ _ x
  rw [lineCode_val,lineCode_val]
  exact congrArg (gmOf t) (congrArg Ink.un (h φ ((X.rawEquiv s).symm x)))

lemma gap_ext {L M : Paper X Y}
    (h : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S) (x : X.pt s) (y : Y.pt s),
      gap L φ x y = gap M φ x y) :
    L = M :=
  tr_ext fun φ z => by rw [← pairPt_fst_snd z]; apply h

namespace Biext

variable {B C : Biext X Y}

lemma ext'
    (h : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S) (x : X.pt s) (y : Y.pt s),
      gap B.L φ x y = gap C.L φ x y)
    (l : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x x' : X.pt s) (y : Y.pt s), B.l x x' y = C.l x x' y)
    (r : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s) (y y' : Y.pt s), B.r x y y' = C.r x y y') :
    B = C := by
  have hl := gap_ext h
  rcases B with ⟨⟨⟩⟩
  rcases C with ⟨⟨⟩⟩
  congr 1
  congr 1
  · funext; apply l
  · funext; apply r

lemma flip_flip (B : Biext X Y) : B.flip.flip = B := by
  apply ext' <;> intros <;> simp

lemma pull_id (B : Biext X Y) : B.pull (𝟙 X) (𝟙 Y) = B := by
  apply ext' <;> intros <;> simp

lemma pull_pull {X' Y' U V : AGp (Sp k)} (B : Biext U V)
    (f : X' ⟶ U) (g : Y' ⟶ V) (f' : X ⟶ X') (g' : Y ⟶ Y') :
    (B.pull f g).pull f' g' = B.pull (f' ≫ f) (g' ≫ g) := by
  apply ext' <;> intros <;> simp

variable {k' : Type} [CommRing k'] {X' Y' : AGp (Sp k')} {u : Sp k ⟶ Sp k'}

lemma flip_pull {U V : AGp (Sp k)} (B : Biext U V) (f : X ⟶ U) (g : Y ⟶ V) :
    (B.pull f g).flip = B.flip.pull g f := by
  apply ext' <;> intros <;> simp

lemma flip_base (B : Biext X' Y') (a : Cart u X X') (b : Cart u Y Y') :
    (B.base a b).flip = B.flip.base b a := by
  apply ext' <;> intros <;> simp [gap_carry _ _ _ rfl,base_l _ _ _ rfl,base_r _ _ _ rfl]

lemma pull_base {U V : AGp (Sp k)} {U' V' : AGp (Sp k')}
    {a : Cart u X X'} {b : Cart u Y Y'} {c : Cart u U U'} {d : Cart u V V'}
    {f : X ⟶ U} {f' : X' ⟶ U'} {g : Y ⟶ V} {g' : Y' ⟶ V'}
    (B : Biext U' V') (hf : a.Comm c f f') (hg : b.Comm d g g') :
    (B.base c d).pull f g = (B.pull f' g').base a b := by
  apply ext' <;> intros
  · simp [gap_carry _ _ _ rfl, hf.pt, hg.pt]
  · simp [base_l _ _ _ rfl, hf.pt, hg.pt]
  · simp [base_r _ _ _ rfl, hf.pt, hg.pt]

lemma base_base {k'' : Type} [CommRing k''] {v : Sp k' ⟶ Sp k''} {X'' Y'' : AGp (Sp k'')}
    (B : Biext X'' Y'') (a : Cart u X X') (b : Cart u Y Y')
    (c : Cart v X' X'') (d : Cart v Y' Y'') :
    (B.base c d).base a b = B.base (a.comp c) (b.comp d) := by
  apply ext' <;> intros
  · rw [base_L,base_L,gap_carry _ _ _ rfl,gap_carry _ _ _ rfl,base_L,
      gap_carry _ _ _ (Scheme.pt.pt_comp ..),Cart.comp_pt _ _ rfl rfl,Cart.comp_pt _ _ rfl rfl]
  · rw [base_l _ _ _ rfl,base_l _ _ _ rfl,base_l _ _ _ (Scheme.pt.pt_comp ..)]
    simp [Cart.comp_pt _ _ rfl rfl]
  · rw [base_r _ _ _ rfl,base_r _ _ _ rfl,base_r _ _ _ (Scheme.pt.pt_comp ..)]
    simp [Cart.comp_pt _ _ rfl rfl]

lemma base_id (B : Biext X Y) : B.base (.id X) (.id Y) = B := by
  apply ext' <;> intros
  · rw [base_L,gap_carry _ _ _ (Scheme.pt.pt_id ..)]; simp
  · rw [base_l _ _ _ (Scheme.pt.pt_id ..)]; simp
  · rw [base_r _ _ _ (Scheme.pt.pt_id ..)]; simp

end Biext

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
