module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Frame
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineMult
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# From lines to biextensions

On products of abelian varieties, biextension structures are unique,
as are gauges; existing line isomorphisms give gauges. It suffices
for constructing a structure to have additivity up to line isomorphism.
Also for integral models with analogous rigidity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

section
variable {k : Type} [CommRing k] {X Y Z W : AGp (Sp k)} {s : (Sp k).pt R} {t : (Sp k).pt S}

/-- Regular frame, via pointwise coordinates. -/
@[ext] structure Coupon (X : AGp (Sp k)) (L : X.alg.X.Line) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} : X.pt s → Ink R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) :
    val (X.map φ h x) = tr L φ x.val + Ink.map φ (val x)

namespace Coupon
variable {L : X.alg.X.Line}

def center (c : Coupon X L)
    (hz : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S),
      tr L φ (0 : X.pt s).val = 0) : Coupon X L where
  val {_} _ _ {s} x := c.val x - c.val (0 : X.pt s)
  move φ h x := by
    have e := c.move φ h 0
    rw [map_zero,hz] at e
    rw [c.move,e,map_sub]; abel

def chain (c : Coupon X L) : (GmGroup k).Cochain X.alg :=
  ⟨fun {_} _ _ {s} x => (Ink.toric s).symm (c.val ((X.rawEquiv s).symm x))⟩

lemma chain_val (c : Coupon X L) (x : X.pt s) :
    Ink.toric s (c.chain.val (X.rawEquiv s x)) = c.val x :=
  (Ink.toric s).apply_symm_apply _

lemma chain_d (c : Coupon X L) : c.chain.d = lineCode X.alg L := by
  ext1
  rename_i R S _ _ _ _ s t φ h x
  obtain ⟨x,rfl⟩ := (X.rawEquiv s).surjective x
  apply (Ink.toric t).injective
  rw [Cochain.d_val,map_sub,Ink.toric_map,c.chain_val,lineCode_val,Ink.toric_gmOf]
  change Ink.toric t (c.chain.val (X.rawEquiv t (X.map φ h x))) - _ = tr L φ x.val
  rw [c.chain_val,c.move,add_sub_cancel_right]

lemma trivial [IsLocallyNoetherian (Sp k)] (c : Coupon X L) : L.Isomorphic 1 :=
  lineCode_split.mp ⟨_,c.chain_d⟩

lemma iff [IsLocallyNoetherian (Sp k)] : L.Isomorphic 1 ↔ Nonempty (Coupon X L) := by
  refine ⟨fun h => ?_, fun ⟨c⟩ => c.trivial⟩
  obtain ⟨b,hb⟩ := lineCode_split.mpr h
  exact ⟨{
    val := fun x => Ink.toric _ (b.val (X.rawEquiv _ x))
    move := by
      intro R S _ _ _ _ s t φ e x
      change Ink.toric t (b.val (transferPt _ φ e (X.rawEquiv s x))) = _
      rw [b.move,hb,map_add,lineCode_val,Ink.toric_gmOf,Ink.toric_map]
      rfl }⟩

lemma centered [IsLocallyNoetherian (Sp k)] (h : L.Isomorphic 1)
    (hz : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} (φ : R →+* S),
      tr L φ (0 : X.pt s).val = 0) :
    ∃ c : Coupon X L, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}, c.val (0 : X.pt s) = 0 := by
  obtain ⟨c⟩ := iff.mp h
  exact ⟨c.center hz, by intros; exact sub_self _⟩

end Coupon

lemma iso_div {U : Scheme.{0}} {L M : U.Line} : (L / M).Isomorphic 1 ↔ L.Isomorphic M := by
  constructor
  · intro h
    simpa using h.mul (.refl M)
  · intro h
    simpa [div_eq_mul_inv] using h.mul (.refl M⁻¹)

/-- Criterion to force rigidity (no nonconstant nowhere-vanishing functions). -/
structure Solid (X : AGp (Sp k)) : Prop where
  tie (c : Coupon X 1) {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : X.pt s) :
    c.val x = c.val (0 : X.pt s)

lemma Solid.lock (h : Solid X)
    (u : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}, X.pt s → Ink R)
    (x : X.pt s) (z : u (0 : X.pt s) = 0)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t) (x : X.pt s),
      u (X.map φ h x) = Ink.map φ (u x)) :
    u x = 0 :=
  (h.tie ⟨u, by simpa⟩ x).trans z

structure SolidFamily (P : AGp (Sp k) → Prop) : Prop where
  at_obj {X : AGp (Sp k)} : P X → Solid X
  prod {X Y : AGp (Sp k)} : P X → P Y → P (X.prod Y)

namespace SolidFamily

variable {P : AGp (Sp k) → Prop}

lemma lock2 (p : SolidFamily P) (hx : P X) (hy : P Y)
    (u : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → Y.pt s → Ink R)
    (x : X.pt s) (y : Y.pt s) (hz' : u (0 : X.pt s) 0 = 0)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t)
      (x : X.pt s) (y : Y.pt s),
      u (X.map φ h x) (Y.map φ h y)
        = Ink.map φ (u x y)) :
    u x y = 0 := by
  simpa using (p.at_obj (p.prod hx hy)).lock
    (fun v => u ((fst ..).pt _ v) ((snd ..).pt _ v))
    (pairPt x y) (by simpa) (by intros; simp [m])

lemma lock3 (p : SolidFamily P) (hx : P X) (hy : P Y) (hz : P Z)
    (u : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → Y.pt s → Z.pt s → Ink R)
    (x : X.pt s) (y : Y.pt s) (z : Z.pt s) (hz' : u (0 : X.pt s) 0 0 = 0)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t)
      (x : X.pt s) (y : Y.pt s) (z : Z.pt s),
      u (X.map φ h x) (Y.map φ h y) (Z.map φ h z)
        = Ink.map φ (u x y z)) :
    u x y z = 0 := by
  simpa using p.lock2 (p.prod hx hy) hz
    (fun v => u ((fst ..).pt _ v) ((snd ..).pt _ v))
    (pairPt x y) z (by simpa) (by intros; simp [m])

lemma lock4 (p : SolidFamily P) (hx : P X) (hy : P Y) (hz : P Z) (hw : P W)
    (u : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → Y.pt s → Z.pt s → W.pt s → Ink R)
    (x : X.pt s) (y : Y.pt s) (z : Z.pt s) (w : W.pt s) (hz' : u (0 : X.pt s) 0 0 0 = 0)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t)
      (x : X.pt s) (y : Y.pt s) (z : Z.pt s) (w : W.pt s),
      u (X.map φ h x) (Y.map φ h y) (Z.map φ h z) (W.map φ h w)
        = Ink.map φ (u x y z w)) :
    u x y z w = 0 := by
  simpa using p.lock3 (p.prod hx hy) hz hw
    (fun v => u ((fst ..).pt _ v) ((snd ..).pt _ v))
    (pairPt x y) z w (by simpa) (by intros; simp [m])

end SolidFamily

variable {P : AGp (Sp k) → Prop}

namespace BiDraft

lemma one (B : BiDraft X Y) (p : SolidFamily P) (hx : P X) (hy : P Y)
    (x : X.pt s) (y : Y.pt s) : B.l 0 x y = 0 := by
  refine p.lock2 hx hy (fun x y => B.l 0 x y) x y B.origin_l ?_
  intro _ _ _ _ _ _ _ _ φ e x y
  simpa using B.move_l φ e 0 x y

lemma three (B : BiDraft X Y) (p : SolidFamily P) (hx : P X)
    (x x' : X.pt s) : B.l x x' 0 = 0 := by
  refine p.lock2 hx hx (fun x x' => B.l x x' 0) x x' B.origin_l ?_
  intro _ _ _ _ _ _ _ _ φ e x x'
  simpa using B.move_l φ e x x' 0

lemma comm (B : BiDraft X Y) (p : SolidFamily P) (hx : P X) (hy : P Y)
    (x x' : X.pt s) (y : Y.pt s) : B.l x x' y = B.l x' x y := by
  refine sub_eq_zero.mp (p.lock3 hx hx hy
    (fun x x' y => B.l x x' y - B.l x' x y) x x' y (sub_self _) ?_)
  intros
  rw [B.move_l,B.move_l,map_sub]
  simp only [add_comm]
  abel

lemma assoc (B : BiDraft X Y) (p : SolidFamily P) (hx : P X) (hy : P Y)
    (a b c : X.pt s) (y : Y.pt s) :
    B.l (a+b) c y + B.l a b y = B.l a (b+c) y + B.l b c y := by
  refine sub_eq_zero.mp (p.lock4 hx hx hx hy
    (fun a b c y => B.l (a+b) c y + B.l a b y - (B.l a (b+c) y + B.l b c y)) a b c y (by simp) ?_)
  intros
  rw [← map_add, ← map_add, B.move_l, B.move_l, B.move_l, B.move_l,
      map_sub, map_add, map_add]
  simp only [add_assoc]
  abel

def finish (B : BiDraft X Y) (p : SolidFamily P) (hx : P X) (hy : P Y) : Biext X Y where
  toBiDraft := B
  l_one := B.one p hx hy
  l_three := B.three p hx
  r_one := B.turn.three p hy
  r_two x y := B.turn.one p hy hx y x
  comm_l := B.comm p hx hy
  comm_r x y y' := B.turn.comm p hy hx y y' x
  assoc_l := B.assoc p hx hy
  assoc_r x a b c := B.turn.assoc p hy hx a b c x
  quad x x' y y' := by
    refine sub_eq_zero.mp (p.lock4 hx hx hy hy (fun x x' y y' =>
      B.r (x+x') y y' + B.l x x' y + B.l x x' y' -
      (B.l x x' (y+y') + B.r x y y' + B.r x' y y')) x x' y y'
      (by simp [B.origin_l, B.origin_r]) ?_)
    intros
    rw [← map_add, ← map_add, B.move_l, B.move_l, B.move_l, B.move_r, B.move_r, B.move_r]
    simp only [map_sub,map_add]
    abel

end BiDraft

/-- Line for additivity on left. -/
def combine (L : Paper X Y) : Paper (X.prod X) Y :=
  fetch L (fst X X + snd X X) (𝟙 _) /
    fetch L (fst ..) (𝟙 _) / fetch L (snd ..) (𝟙 _)

lemma gap_combine (L : Paper X Y) (φ : R →+* S) (x x' : X.pt s) (y : Y.pt s) :
    gap (combine L) φ (pairPt x x') y =
      gap L φ (x+x') y - gap L φ x y - gap L φ x' y := by
  rw [gap,combine,tr_div,tr_div,← gap,← gap,← gap]
  simp

namespace BiDraft

lemma exists_of_adds [IsLocallyNoetherian (Sp k)] {L : Paper X Y} (hx : Axial L)
    (hl : (combine L).Isomorphic 1) (hr : (combine (flop L)).Isomorphic 1) :
    ∃ B : BiDraft X Y, B.L = L := by
  obtain ⟨l,hzl⟩ := Coupon.centered hl (by
    intro _ _ _ _ _ _ _ φ
    rw [← pairPt_zero,← gap]
    simpa [hx.zero_left] using gap_combine L φ 0 0 0)
  obtain ⟨r,hzr⟩ := Coupon.centered hr (by
    intro _ _ _ _ _ _ _ φ
    rw [← pairPt_zero,← gap]
    simpa [hx.zero_left] using gap_combine (flop L) φ 0 0 0)
  exact ⟨{
    L := L
    ax := hx
    l x x' y := l.val (pairPt (pairPt x x') y)
    origin_l := by intros; simp [hzl]
    r x y y' := r.val (pairPt (pairPt y y') x)
    origin_r := by intros; simp [hzr]
    move_l := by intros; rw [← map_pairPt, ← map_pairPt, l.move, ← gap, gap_combine]
    move_r := by intros; rw [← map_pairPt, ← map_pairPt, r.move, ← gap, gap_combine]; simp
  }, rfl⟩

def receipt (B : BiDraft X Y) :
    Coupon ((X.prod X).prod Y) (combine B.L) where
  val z :=
    B.l ((fst ..).pt _ ((fst ..).pt _ z))
      ((snd ..).pt _ ((fst ..).pt _ z)) ((snd ..).pt _ z)
  move φ h z := by
    simp [B.move_l, ← gap_combine,pairPt_fst_snd]
    rw [gap,pairPt_fst_snd]

@[simp] lemma receipt_val (B : BiDraft X Y) (x x' : X.pt s) (y : Y.pt s) :
    B.receipt.val (pairPt (pairPt x x') y) = B.l x x' y := by simp [receipt]

lemma adds [IsLocallyNoetherian (Sp k)] (B : BiDraft X Y) :
    (combine B.L).Isomorphic 1 := B.receipt.trivial

end BiDraft

lemma exists_bi [IsLocallyNoetherian (Sp k)] (p : SolidFamily P) (hx : P X) (hy : P Y)
    {L : Paper X Y} (ha : Axial L)
    (hl : (combine L).Isomorphic 1) (hr : (combine (flop L)).Isomorphic 1) :
    ∃ B : Biext X Y, B.L = L := by
  obtain ⟨B,hB⟩ := BiDraft.exists_of_adds ha hl hr
  exact ⟨B.finish p hx hy, hB⟩

namespace Gauge

variable {B C : Biext X Y}

def coupon (g : Gauge B C) : Coupon (X.prod Y) (C.L / B.L) where
  val z := g.val ((fst ..).pt _ z) ((snd ..).pt _ z)
  move := by
    intros
    simp [g.move,gap]

@[simp] lemma coupon_val (g : Gauge B C) (x : X.pt s) (y : Y.pt s) :
    g.coupon.val (pairPt x y) = g.val x y := by simp [coupon]

lemma iso [IsLocallyNoetherian (Sp k)] (g : Gauge B C) : B.L.Isomorphic C.L :=
  (iso_div.mp g.coupon.trivial).symm

/-- An origin-normalized line morphism gives a gauge. -/
def make (p : SolidFamily P) (hx : P X) (hy : P Y)
    (v : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → Y.pt s → Ink R)
    (hz : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      v (0 : X.pt s) 0 = 0)
    (move : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S}
      (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) (y : Y.pt s),
      v (X.map φ h x) (Y.map φ h y) =
        gap C.L φ x y - gap B.L φ x y + Ink.map φ (v x y)) :
    Gauge B C where
  val := v
  move := move
  left x x' y := by
    refine sub_eq_zero.mp (p.lock3 hx hx hy (fun x x' y =>
      v (x+x') y - (C.l x x' y - B.l x x' y + v x y + v x' y))
      x x' y (by simp [hz]) ?_)
    intros
    rw [← map_add, move,C.move_l,B.move_l,move,move]
    simp only [map_sub,map_add]; abel
  right x y y' := by
    refine sub_eq_zero.mp (p.lock3 hx hy hy (fun x y y' =>
      v x (y+y') - (C.r x y y' - B.r x y y' + v x y + v x y'))
      x y y' (by simp [hz]) ?_)
    intros
    rw [← map_add, move,C.move_r,B.move_r,move,move]
    simp only [map_sub,map_add]; abel

lemma iff [IsLocallyNoetherian (Sp k)] (p : SolidFamily P) (hx : P X) (hy : P Y) :
    Nonempty (Gauge B C) ↔ B.L.Isomorphic C.L := by
  refine ⟨fun ⟨g⟩ => g.iso, fun h => ?_⟩
  obtain ⟨c,hz⟩ := Coupon.centered (iso_div.mpr h.symm) (by
    intros; rw [tr_div,← pairPt_zero,← gap,← gap]; simp)
  exact ⟨make p hx hy (fun x y => c.val (pairPt x y))
    (by intros; rw [pairPt_zero,hz])
    (by intros; rw [← map_pairPt,c.move,tr_div]; rfl)⟩

lemma uniq (p : SolidFamily P) (hx : P X) (hy : P Y) (g h : Gauge B C) : g = h := by
  ext1
  funext _ _ _ _ x y
  exact sub_eq_zero.mp (p.lock2 hx hy (fun x y => g.val x y - h.val x y)
    x y (by simp) (by intros; rw [g.move,h.move,map_sub]; abel))

end Gauge

lemma Biext.uniq [IsLocallyNoetherian (Sp k)] (p : SolidFamily P) (hx : P X) (hy : P Y)
    {B C : Biext X Y} (e : B.L = C.L) : B = C := by
  let g : Gauge B C := Gauge.make p hx hy (fun _ _ => 0) (by intros; rfl) (by simp [e])
  apply ext'
  · intros; rw [e]
  · intro _ _ _ _ x x' y
    have := g.left x x' y
    change 0 = _ - _ + 0 + 0 at this
    rw [add_zero,add_zero] at this
    exact (sub_eq_zero.mp this.symm).symm
  · intro _ _ _ _ x y y'
    have := g.right x y y'
    change 0 = _ - _ + 0 + 0 at this
    rw [add_zero,add_zero] at this
    exact (sub_eq_zero.mp this.symm).symm

end

section
variable {k : Type} [Field k] {X Y : AGp (Sp k)}

lemma solidAV : SolidFamily (AbVar (S := Sp k)) where
  prod := AbVar.prod
  at_obj {X} h := by
    have := h.proper
    have := h.toGood.integral_domain
    have := gm_affine k
    constructor; intro c R _ _ s x
    let c' := c.center (by simp)
    let o := X.rawEquiv s 0
    have ho : c'.chain.val o = 0 := by
      apply (Ink.toric s).injective
      rw [c'.chain_val,map_zero]
      exact sub_self _
    have hc : c'.chain = 0 :=
      Cochain.rigid o (by simp [c'.chain_d]) (by simpa)
    apply sub_eq_zero.mp
    change c'.val x = 0
    rw [← c'.chain_val,hc]; simp

end

section
variable {k : Type} [CommRing k] {X Y Z W : AGp (Sp k)} {s : (Sp k).pt R}

def pl (f : X ⟶ Y) : Y.alg.X.Line →* X.alg.X.Line := f.alg.hom.lineMap

lemma pl_comp (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.alg.X.Line) :
    pl (f ≫ g) L = pl f (pl g L) := by simp [pl]

@[simp] lemma pl_id (L : X.alg.X.Line) : pl (𝟙 X) L = L := by simp [pl]

lemma pl_iso (f : X ⟶ Y) {L M : Y.alg.X.Line} (h : L.Isomorphic M) :
    (pl f L).Isomorphic (pl f M) := h.pull _

@[simp] lemma tr_pl (f : X ⟶ Y) (L : Y.alg.X.Line) (φ : R →+* S) (x : X.pt s) :
    tr (pl f L) φ x.val = tr L φ (f.pt s x).val := tr_gp ..

lemma div_iso {U : Scheme.{0}} {L M N P : U.Line} (h : L.Isomorphic M) (g : N.Isomorphic P) :
    (L/N).Isomorphic (M/P) := by rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul g.inv

def OnAxes (L : Paper X Y) : Prop :=
  (pl (inl X Y) L).Isomorphic 1 ∧ (pl (inr X Y) L).Isomorphic 1

lemma OnAxes.iso {L M : Paper X Y} (h : OnAxes L) (i : L.Isomorphic M) : OnAxes M :=
  ⟨(pl_iso _ i.symm).trans h.1, (pl_iso _ i.symm).trans h.2⟩

lemma axial_iff [IsLocallyNoetherian (Sp k)] (L : Paper X Y) :
    Axial L ↔ pl (inl X Y) L = 1 ∧ pl (inr X Y) L = 1 := by
  constructor
  · intro h
    constructor
    · refine tr_ext fun φ x => ?_
      rw [tr_one,tr_pl]; simp; apply h.zero_right
    · refine tr_ext fun φ x => ?_
      rw [tr_one,tr_pl]; simp; apply h.zero_left
  · rintro ⟨hl,hr⟩
    refine ⟨fun φ y => ?_, fun φ x => ?_⟩
    · simpa [gap] using congrArg (tr · φ y.val) hr
    · simpa [gap] using congrArg (tr · φ x.val) hl

lemma Axial.onAxes [IsLocallyNoetherian (Sp k)] {L : Paper X Y} (h : Axial L) : OnAxes L := by
  obtain ⟨hl,hr⟩ := (axial_iff L).mp h
  rw [OnAxes,hl,hr]; exact ⟨.refl _, .refl _⟩

/-- Normalize on axes. -/
def trimLine (L : Paper X Y) : Paper X Y :=
  L / pl (fst X Y) (pl (inl X Y) L) /
    pl (snd X Y) (pl (inr X Y) L) * pl 0 (pl (inl X Y) L)

lemma gap_trim (L : Paper X Y) (φ : R →+* S) (x : X.pt s) (y : Y.pt s) :
    gap (trimLine L) φ x y =
      gap L φ x y - gap L φ x 0 - gap L φ 0 y + gap L φ (0 : X.pt s) 0 := by
  simp [gap, trimLine]

lemma axial_trim (L : Paper X Y) : Axial (trimLine L) := by
  constructor <;> intros <;> rw [gap_trim] <;> abel

lemma OnAxes.trim {L : Paper X Y} (h : OnAxes L) : (trimLine L).Isomorphic L := by
  simpa [trimLine] using (div_iso (div_iso (.refl L) (pl_iso (fst X Y) h.1))
    (pl_iso (snd X Y) h.2)).mul (pl_iso 0 h.1)

lemma Axial.trim [IsLocallyNoetherian (Sp k)] {L : Paper X Y} (h : Axial L) :
    trimLine L = L := by
  obtain ⟨hl,hr⟩ := (axial_iff L).mp h
  simp [trimLine, hl, hr]

lemma trim_iso {L M : Paper X Y} (i : L.Isomorphic M) :
    (trimLine L).Isomorphic (trimLine M) :=
  (div_iso (div_iso i (pl_iso _ (pl_iso _ i))) (pl_iso _ (pl_iso _ i))).mul
    (pl_iso _ (pl_iso _ i))

def squareLine (L : X.alg.X.Line) : Paper X X :=
  pl (fst X X + snd X X) L / pl (fst X X) L / pl (snd X X) L * pl 0 L

lemma gap_square (L : X.alg.X.Line) (φ : R →+* S) (x y : X.pt s) :
    gap (squareLine L) φ x y =
      tr L φ (x+y).val - tr L φ x.val - tr L φ y.val + tr L φ (0 : X.pt s).val := by
  simp [gap,squareLine]

lemma axial_square (L : X.alg.X.Line) : Axial (squareLine L) := by
  constructor <;> intros <;> rw [gap_square] <;> simp

lemma square_iso {L M : X.alg.X.Line} (i : L.Isomorphic M) :
    (squareLine L).Isomorphic (squareLine M) :=
  (div_iso (div_iso (pl_iso _ i) (pl_iso _ i)) (pl_iso _ i)).mul (pl_iso _ i)

def crest (L : Paper X X) : X.alg.X.Line :=
  pl (pair (𝟙 X) (𝟙 X)) L

lemma tr_crest (L : Paper X X) (φ : R →+* S) (x : X.pt s) :
    tr (crest L) φ x.val = gap L φ x x := by
  simp [crest,gap]

lemma crest_iso {L M : Paper X X} (i : L.Isomorphic M) :
    (crest L).Isomorphic (crest M) := pl_iso _ i

lemma fetch_iso {L M : Paper X Y} (i : L.Isomorphic M) (f : Z ⟶ X) (g : W ⟶ Y) :
    (fetch L f g).Isomorphic (fetch M f g) := i.pull _

lemma flop_iso {L M : Paper X Y} (i : L.Isomorphic M) :
    (flop L).Isomorphic (flop M) := i.pull _

variable {k' : Type} [CommRing k'] {u : Sp k ⟶ Sp k'} {X' Y' : AGp (Sp k')}
  {s' : (Sp k').pt R}

def cl (a : Cart u X X') : X'.alg.X.Line →* X.alg.X.Line := a.alg.hom.lineMap

lemma cl_iso (a : Cart u X X') {L M : X'.alg.X.Line} (i : L.Isomorphic M) :
    (cl a L).Isomorphic (cl a M) := i.pull _

lemma tr_cl (a : Cart u X X') (e : u.pt s = s') (L : X'.alg.X.Line)
    (φ : R →+* S) (x : X.pt s) :
    tr (cl a L) φ x.val = tr L φ (a.pt e x).val := tr_pull _ _ _ _

lemma carry_iso {L M : Paper X' Y'} (i : L.Isomorphic M)
    (a : Cart u X X') (b : Cart u Y Y') :
    (carry L a b).Isomorphic (carry M a b) := i.pull _

variable [IsLocallyNoetherian (Sp k)]

@[simp] lemma flop_square (L : X.alg.X.Line) : flop (squareLine L) = squareLine L :=
  gap_ext fun _ x y => by rw [gap_flop, gap_square, gap_square, add_comm y]; abel

lemma carry_flop (a : Cart u X X') (b : Cart u Y Y') (L : Paper X' Y') :
    carry (flop L) b a = flop (carry L a b) :=
  gap_ext fun _ _ _ => by simp [gap_carry _ _ _ rfl]

lemma carry_trim (a : Cart u X X') (b : Cart u Y Y') (L : Paper X' Y') :
    carry (trimLine L) a b = trimLine (carry L a b) :=
  gap_ext fun _ _ _ => by simp [gap_carry _ _ _ rfl,gap_trim]

lemma carry_combine (a : Cart u X X') (b : Cart u Y Y') (L : Paper X' Y') :
    carry (combine L) (a.prod a) b = combine (carry L a b) := by
  refine gap_ext fun _ z _ => ?_
  obtain ⟨x,x',rfl⟩ : ∃ x x', pairPt x x' = z := ⟨_,_,pairPt_fst_snd z⟩
  simp [gap_carry _ _ _ rfl,gap_combine,Cart.prod_pt]

lemma carry_square (a : Cart u X X') (L : X'.alg.X.Line) :
    carry (squareLine L) a a = squareLine (cl a L) :=
  gap_ext fun _ _ _ => by simp [gap_carry _ _ _ rfl,gap_square,tr_cl _ rfl]

lemma carry_crest (a : Cart u X X') (L : Paper X' X') :
    cl a (crest L) = crest (carry L a a) :=
  tr_ext fun _ _ => by simp [tr_cl _ rfl,tr_crest,gap_carry _ _ _ rfl]

end

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
