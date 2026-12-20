module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Gluing

/-!
# Interpreting pointwise frame coordinates

* Frames of the line on any local point identified with Ink; pullbacks.
* Coupon identifies global regular frames.
* Biextensions without strict normalization can be normalized.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

namespace FrameEval

variable {X Y : Scheme.{0}} {L : X.Line}

/-- Value of a (possibly raw) frame in the fiber at x. -/
def shade (x : X.pt R) (a : X.Rawˣ) : Ink R := Ink.fromU (x.evalU a)

@[simp] lemma shade_mul (x : X.pt R) (a b : X.Rawˣ) :
    shade x (a*b) = shade x a + shade x b := by simp [shade]

lemma shade_pt (x : X.pt R) (f : X ⟶ Y) (a : Y.Rawˣ) :
    shade (f.pt x) a = shade x (f.rawUnitMap a) := by rw [shade, x.evalU_pt]; rfl

lemma move {x : X.pt R} (φ : R →+* S) {a : X.Rawˣ} (h : L.RegAt x.support a.val) :
    shade (x.map φ) a = tr L φ x + Ink.map φ (shade x a) :=
  Ink.un.injective (LineBundle.evalU_travel x φ h)

def coeff (v : (Sp R).Rawˣ) := shade (Sp.pt (.id R)) v

lemma coeff_mul (v w : (Sp R).Rawˣ) :
    coeff (v*w) = coeff v + coeff w := shade_mul ..

lemma coeff_fun (u : Rˣ) : coeff (Units.map Sp.raw.toMonoidHom u) = Ink.fromU u :=
  Ink.val_injective <| show (Sp.pt (.id R)).eval (Sp.raw u) = ↑u from by simp

lemma pull (x : X.pt R) {a : X.Rawˣ} (h : L.RegAt x.support a.val) :
    (x.hom.lineMap L).Reg (x.hom.rawUnitMap a).val ∧
    coeff (x.hom.rawUnitMap a) = shade x a := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  refine ⟨fun y => (hU ((x.specializes_support y).mem_open U.isOpen hx)).pull .., ?_⟩
  rw [coeff, ← shade_pt, x.pt_hom_id]

lemma transport (x : X.pt R) (φ : R →+* S)
    {v : (Sp R).Rawˣ} (h : (x.hom.lineMap L).Reg v.val) :
    ((x.map φ).hom.lineMap L).Reg ((Sp.map φ).rawUnitMap v).val ∧
    coeff ((Sp.map φ).rawUnitMap v) = tr L φ x + Ink.map φ (coeff v) := by
  obtain ⟨h',e⟩ := pull (Sp.pt φ) (h _)
  refine ⟨?_, e.trans ?_⟩
  · change ((Sp.map φ ≫ x.hom).lineMap _).Reg _
    simpa using! h'
  · simpa [tr_pull,x.pt_hom_id,coeff] using
      move (x := Sp.pt (.id R)) φ (L := x.hom.lineMap L) (a := v) (h _)

lemma coeff_ext {M : (Sp R).Line} {v w : (Sp R).Rawˣ}
    (hv : M.Reg v.val) (hw : M.Reg w.val) (e : coeff v = coeff w) : v = w := by
  refine Units.ext (funext fun y => ?_)
  let x := Sp.pt (.id R)
  let φ := ((Sp R).ptOs y).toRingHom
  have : x.map φ = (Sp R).ptOs y := by simp [x,φ]
  have h : shade ((Sp R).ptOs y) v = shade ((Sp R).ptOs y) w := by
    rw [← this, move _ (hv _), move _ (hw _), show shade x v = _ from e]
    rfl
  simpa [shade] using congrArg Ink.val h

lemma coeff_bijective (L : X.Line) (x : X.pt R) :
    Function.Bijective (fun v : {v : (Sp R).Rawˣ // (x.hom.lineMap L).Reg v.val} => coeff v.val) := by
  refine ⟨fun v w e => Subtype.ext (coeff_ext v.property w.property e), fun z => ?_⟩
  obtain ⟨a,ha⟩ := L.exists_frame' x.support
  obtain ⟨hr,e⟩ := pull x ha
  let b := Units.map Sp.raw.toMonoidHom (Ink.un (z - shade x a))
  have hb (y : Sp R) : (Sp R).RegAt y b := Sp.regAt_raw ..
  refine ⟨⟨b * x.hom.rawUnitMap a, fun y => ?_⟩, ?_⟩
  · exact (hr y).left_mul' (hb y)
  · change coeff (_ * _) = _
    rw [coeff_mul,coeff_fun,e]; simp

end FrameEval

variable {k : Type} [CommRing k] {X Y : AGp (Sp k)} {s : (Sp k).pt R}

namespace Coupon

open FrameEval
variable {L : X.alg.X.Line}

def ofFrame (a : {a : X.alg.X.Rawˣ // L.Reg a.val}) : Coupon X L where
  val x := shade x.val a.val
  move φ _ _ := FrameEval.move φ (a.property _)

lemma ofFrame_bijective [IsLocallyNoetherian (Sp k)] (L : X.alg.X.Line) :
    Function.Bijective (ofFrame (L := L)) := by
  refine ⟨fun a b e => ?_, fun c => ?_⟩
  · refine Subtype.ext (Units.ext (AGp.raw_ext (X := X.alg) (fun {R} _ _ {s} x => ?_)))
    exact congrArg (fun c : Coupon X L => (c.val ((X.rawEquiv s).symm x)).val) e
  · refine ⟨⟨c.chain.unit, section_unit c.chain_d⟩, ?_⟩
    ext1
    funext _ _ _ s x
    rw [← chain_val c]
    exact Ink.un.injective ((locality_line c.chain_d).unit_eval (X.rawEquiv s x))

end Coupon

section
variable {L : Paper X Y}

/-- Extend both axis identifications to a single line isomorphism from
the strict normalization. -/
lemma trim_extension
    (a : Coupon X (pl (inl X Y) L)) (b : Coupon Y (pl (inr X Y) L))
    (e : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      a.val (0 : X.pt s) = b.val (0 : Y.pt s)) :
    ∃ c : Coupon (X.prod Y) (L / trimLine L),
      (∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : X.pt s),
        c.val (pairPt x 0) = a.val x) ∧
      (∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (y : Y.pt s),
        c.val (pairPt 0 y) = b.val y) := by
  refine ⟨{
    val := fun {_} _ _ {s} z =>
      a.val ((fst ..).pt _ z) + b.val ((snd ..).pt _ z) - a.val (0 : X.pt s)
    move := ?_
  }, ?_, ?_⟩
  · intro R S _ _ _ _ s t φ h z
    obtain ⟨x,y,rfl⟩ : ∃ x y, pairPt x y = z := ⟨_,_,pairPt_fst_snd z⟩
    have h0 := a.move φ h 0
    rw [map_zero] at h0
    rw [tr_div,← gap,← gap,gap_trim]
    simp [h0,a.move,b.move,gap]
    abel
  · simp [e]
  · simp

/-- Strict normalization of a biextension given on a line without strict
axes. In fact just origin-normalized addition laws suffice. -/
lemma normalize_biext {P : AGp (Sp k) → Prop} (p : SolidFamily P) (hx : P X) (hy : P Y)
    (a : Coupon X (pl (inl X Y) L)) (b : Coupon Y (pl (inr X Y) L))
    (e : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      a.val (0 : X.pt s) = b.val (0 : Y.pt s))
    (l : Coupon ((X.prod X).prod Y) (combine L))
    (r : Coupon ((Y.prod Y).prod X) (combine (flop L)))
    (hl : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      l.val (s := s) 0 + a.val (s := s) 0 = 0)
    (hr : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      r.val (s := s) 0 + a.val (s := s) 0 = 0) :
    ∃ (B : Biext X Y) (c : Coupon (X.prod Y) (L / B.L)),
      (∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : X.pt s),
        c.val (pairPt x 0) = a.val x) ∧
      (∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (y : Y.pt s),
        c.val (pairPt 0 y) = b.val y) ∧
      (∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x x' : X.pt s) (y : Y.pt s),
        B.l x x' y + c.val (pairPt (x+x') y) =
          l.val (pairPt (pairPt x x') y) + c.val (pairPt x y) + c.val (pairPt x' y)) ∧
      (∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : X.pt s) (y y' : Y.pt s),
        B.r x y y' + c.val (pairPt x (y+y')) =
          r.val (pairPt (pairPt y y') x) + c.val (pairPt x y) + c.val (pairPt x y')) := by
  obtain ⟨c,ca,cb⟩ := trim_extension a b e
  have c0 {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} :
      c.val (s := s) 0 = a.val (s := s) 0 := by rw [← pairPt_zero,ca]
  refine ⟨BiDraft.finish {
    L := trimLine L
    ax := axial_trim L
    l x x' y :=
      l.val (pairPt (pairPt x x') y) + c.val (pairPt x y) + c.val (pairPt x' y) -
        c.val (pairPt (x+x') y)
    r x y y' :=
      r.val (pairPt (pairPt y y') x) + c.val (pairPt x y) + c.val (pairPt x y') -
        c.val (pairPt x (y+y'))
    origin_l := by simp [c0,hl]
    origin_r := by simp [c0,hr]
    move_l := ?_
    move_r := ?_
  } p hx hy, c, ca, cb, fun _ _ _ => sub_add_cancel .., fun _ _ _ => sub_add_cancel ..⟩
  all_goals
    intros
    rw [← map_add]
    simp only [← map_pairPt,Coupon.move,tr_div]
    repeat rw [← gap]
    simp only [gap_combine,gap_flop,map_add,map_sub]
    abel

lemma gauge_capture {B C : Biext X Y} {P : AGp (Sp k) → Prop} (p : SolidFamily P)
    (hx : P X) (hy : P Y)
    (a : Coupon (X.prod Y) (C.L / B.L))
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}, a.val (s := s) 0 = 0) :
    ∃ g : Gauge B C, g.coupon = a := by
  refine ⟨Gauge.make p hx hy (fun x y => a.val (pairPt x y)) (by intros; simp [h])
    (by intros; rw [← map_pairPt,a.move,tr_div]; rfl), ?_⟩
  ext1
  funext _ _ _ _ z
  rw [← pairPt_fst_snd z,Gauge.coupon_val]
  rfl

end

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
