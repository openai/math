module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Rigidification
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomLocal


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

namespace Depot

variable {k : Type} [CommRing k] {X Y : AGp (Sp k)}
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : (Sp k).pt R} {t : (Sp k).pt S}

lemma makeExt [IsLocallyNoetherian (Sp k)] {c : Y.Code X.alg} (zc : c.ZLT)
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → X.pt s → Y.pt s)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S)
      (h : s.map φ = t) (x y : X.pt s),
      f (X.map φ h x) (X.map φ h y) =
        c.val φ h (X.rawEquiv _ (x+y)) - c.val φ h (X.rawEquiv _ x) -
          c.val φ h (X.rawEquiv _ y) + Y.map φ h (f x y))
    (cm : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x y : X.pt s), f x y = f y x)
    (a : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x y z : X.pt s), f (x+y) z + f x y = f x (y+z) + f y z) :
    ∃ (G : AGp (Sp k)) (i : Y ⟶ G) (p : G ⟶ X) (r : c.ExtRep i p),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x y : G.pt s),
        r.val (x+y) = f (p.pt s x) (p.pt s y) + r.val x + r.val y := by
  let b : Y.Cochain (X.alg.prod X.alg) :=
    ⟨fun z => f (X.run (SFT.fst ..) z) (X.run (SFT.snd ..) z)⟩
  have v {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x y : X.pt s) :
      b.binary x y = f x y := by simp [Cochain.binary, b, duo, run]
  have L : c.IsLaw b := by
    constructor
    · apply (b.d_eq _).mpr
      intro _ _ _ _ _ _ s t φ h z
      obtain ⟨x,y,rfl⟩ := exists_duo z
      rw [transfer_duo, ← Cochain.binary, ← Cochain.binary, v, v, m]
      simp [Code.defect,duo]
    · intros; rw [v,v]; apply cm
    · intros; rw [v,v,v,v,add_comm,a,add_comm]
  obtain ⟨G,i,p,r,d⟩ := L.exists_extRep zc
  exact ⟨G,i,p,r,fun x y => by rw [d,v]; abel⟩

section
variable {k' : Type} [CommRing k'] {u : Sp k ⟶ Sp k'} {U V : AGp (Sp k')}

lemma makeCart [IsLocallyNoetherian (Sp k)]
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → U.pt (u.pt s))
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S)
      (h : s.map φ = t) (x : X.pt s),
      f (X.map φ h x) = U.map φ (along u φ h) (f x))
    (a : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x y : X.pt s), f (x+y) = f x + f y)
    (b : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp k).pt R),
      Function.Bijective (f (s := s))) :
    ∃ c : Cart u X U, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s), c.pt rfl x = f x := by
  let c := U.cart u
  obtain ⟨g,hg⟩ := exists_hom_of_local (fun _ x => (c.pt rfl).symm (f x))
    (fun φ x => (c.pt rfl).injective (by
      simp [m,c.pt_map rfl rfl φ rfl (along u φ rfl)])) (by intros; rw [a,map_add])
  have := isIso_of_local g (fun s => by
    rw [funext (hg s)]
    exact (c.pt rfl).symm.bijective.comp (b s))
  exact ⟨((Cart.ofIso (asIso g)).comp c).cast (Category.id_comp u),
    fun x => by
      rw [Cart.cast_pt,Cart.comp_pt _ _ (Scheme.pt.pt_id _) rfl,Cart.ofIso_pt]
      simp [hg]⟩

lemma commLocal {a : Cart u X U} {b : Cart u Y V} {f : X ⟶ Y} {g : U ⟶ V}
    (m : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : X.pt s),
      b.pt rfl (f.pt s x) = g.pt _ (a.pt rfl x)) :
    a.Comm b f g := by
  have e : f = a.liftMap b g :=
    Hom.ext_local fun s x => (b.pt rfl).injective (by rw [m,Cart.pt_liftMap])
  rw [e]
  apply Cart.comm_liftMap

def liftPoint (a : Cart u X U) (x : U.ratPt) : X.ratPt :=
  (a.pt rfl).symm (U.ratMap _ x)

lemma pt_liftPoint (a : Cart u X U)
    {t : (Sp k').pt k} (e : u.pt (Sp.pt (.id k)) = t) (x) :
    a.pt e (liftPoint a x) = U.ratMap t x := by
  subst t; exact (a.pt rfl).apply_symm_apply _

omit [IsLocalRing R] in
lemma map_liftPoint (a : Cart u X U) {t : (Sp k').pt R} (e : u.pt s = t) (x) :
    a.pt e (X.ratMap s (liftPoint a x)) = U.ratMap t x := by
  rw [ratMap, a.pt_map rfl e _ _ (by rw [← Scheme.pt.pt_map]; simpa using e),
    pt_liftPoint, map_ratMap]

end

def cutMap (x : X.ratPt) (Y : AGp (Sp k)) : Y.alg.X ⟶ (X.prod Y).alg.X :=
  (inr X Y).alg.hom ≫ ((X.prod Y).ratTranslation (pairPt x 0)).hom

omit [IsLocalRing R] in
lemma cutMap_pt (x : X.ratPt) (y : Y.pt s) :
    (cutMap x Y).pt y.val = (pairPt (X.ratMap s x) y).val := by
  rw [cutMap,Scheme.pt.pt_comp,alg_val,pt_ratTranslation]
  simp [ratMap,←pairPt_add]

def cut (L : Paper X Y) (x : X.ratPt) : Y.alg.X.Line := (cutMap x Y).lineMap L

lemma tr_cut (L : Paper X Y) (φ : R →+* S) (x : X.ratPt) (y : Y.pt s) :
    tr (cut L x) φ y.val = gap L φ (X.ratMap s x) y := by
  rw [cut,tr_pull,cutMap_pt]; rfl

lemma lineCode_cut (L : Paper X Y) (x : X.ratPt)
    (φ : R →+* S) (h : s.map φ = t) (y : Y.pt s) :
    Ink.toric t ((lineCode Y.alg (cut L x)).val φ h (Y.rawEquiv _ y)) =
      gap L φ (X.ratMap s x) y := by
  rw [lineCode_val, Ink.toric_gmOf]; exact tr_cut ..

structure Skein (B : Biext X Y) (x : X.ratPt) where
  G : AGp (Sp k)
  i : GmGroup k ⟶ G
  p : G ⟶ Y
  rep : (lineCode Y.alg (cut B.L x)).ExtRep i p
  law {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (a b : G.pt s) :
    rep.val (a+b) = (Ink.toric s).symm (B.r (X.ratMap s x) (p.pt s a) (p.pt s b))
      + rep.val a + rep.val b

lemma skein_exists [IsLocallyNoetherian (Sp k)] (B : Biext X Y) (x : X.ratPt) : Nonempty (Skein B x) := by
  obtain ⟨G,i,p,r,m⟩ := makeExt (lineCode_zlt Y.alg (cut B.L x))
    (fun a b => (Ink.toric _).symm (B.r (X.ratMap _ x) a b))
    (fun φ h a b => (Ink.toric _).injective (by
      simpa [-lineCode_val,lineCode_cut] using B.move_r φ h (X.ratMap _ x) a b))
    (by intros; rw [B.comm_r]) (by intros; rw [← map_add, ← map_add, B.assoc_r])
  exact ⟨⟨G,i,p,r,m⟩⟩

namespace Skein
variable {B : Biext X Y} {x : X.ratPt} (D : Skein B x)

lemma seq : Extension D.i D.p := D.rep.seq

def ink (a : D.G.pt s) : Ink R := Ink.toric _ (D.rep.val a)

def pt (y : Y.pt s) (c : Ink R) : D.G.pt s :=
  D.rep.pt y ((Ink.toric _).symm c)

@[simp] lemma p_pt (y : Y.pt s) (c : Ink R) : D.p.pt s (D.pt y c) = y :=
  D.rep.p_pt ..

@[simp] lemma ink_pt (y : Y.pt s) (c : Ink R) : D.ink (D.pt y c) = c := by
  simp [ink,pt]

lemma ext_pt {a b : D.G.pt s} (e : D.p.pt s a = D.p.pt s b) (g : D.ink a = D.ink b) :
    a = b := D.rep.ext_pt e ((Ink.toric _).injective g)

lemma ink_add (a b : D.G.pt s) :
    D.ink (a+b) =
      B.r (X.ratMap s x) (D.p.pt s a) (D.p.pt s b) + D.ink a + D.ink b := by
  simp [ink,D.law]

@[simp] lemma ink_zero : D.ink (0 : D.G.pt s) = 0 := by
  simpa using (D.ink_add (0 : D.G.pt s) 0).symm

lemma ink_act (a : D.G.pt s) (c : (GmGroup k).pt s) :
    D.ink (a + D.i.pt s c) = D.ink a + Ink.toric _ c := by
  simp [ink,D.rep.act]

@[simp] lemma ink_i (c : (GmGroup k).pt s) : D.ink (D.i.pt s c) = Ink.toric _ c := by
  simpa using D.ink_act 0 c

@[simp] lemma pt_eta (a : D.G.pt s) : D.pt (D.p.pt s a) (D.ink a) = a :=
  D.ext_pt (by simp) (by simp)

lemma ink_map (φ : R →+* S) (h : s.map φ = t) (a : D.G.pt s) :
    D.ink (D.G.map φ h a) =
      gap B.L φ (X.ratMap s x) (D.p.pt s a) + Ink.map φ (D.ink a) := by
  simp [ink,D.rep.val_map,-lineCode_val,lineCode_cut]

lemma ink_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (a : D.G.pt s) :
    D.ink (D.G.map φ h a) = Ink.map φ (D.ink a) := by simp [D.ink_map]

variable {k' : Type} [CommRing k'] {u : Sp k ⟶ Sp k'} {X' Y' : AGp (Sp k')}
  {C : Biext X' Y'} {x' : X'.ratPt} (E : Skein C x')

/-- Identify rows under base change. -/
structure Under (b : Cart u Y Y') (c : Cart u D.G E.G) : Prop where
  comm : c.Comm b D.p E.p
  ink {R : Type} [CommRing R] [IsLocalRing R]
    {s : (Sp k).pt R} {s' : (Sp k').pt R} (e : u.pt s = s') (z : D.G.pt s) :
    E.ink (c.pt e z) = D.ink z

variable {a : Cart u X X'} {b : Cart u Y Y'}

lemma exists_under [IsLocallyNoetherian (Sp k)] (hB : B = C.base a b) (hx : x = liftPoint a x') :
    ∃ c, D.Under E b c := by
  subst B x
  refine (makeCart
    (fun z => E.pt (b.pt rfl (D.p.pt _ z)) (D.ink z)) ?_ ?_ ?_).imp (fun c hc =>
      ⟨commLocal (by intros; simp [hc]), by rintro _ _ _ s _ rfl; simp [hc]⟩)
  · intro R S _ _ _ _ s t φ h z
    apply E.ext_pt (by simp [b.pt_map rfl rfl φ h (along u φ h)])
    simp [ink_map,gap_carry _ _ _ rfl,map_liftPoint]
  · intro R _ _ s x y
    apply E.ext_pt (by simp)
    simp [ink_add,Biext.base_r _ _ _ rfl,map_liftPoint]
  · intro R _ _ s
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun z => D.pt ((b.pt rfl).symm (E.p.pt _ z)) (E.ink z),
        fun z => by simp, fun z => by simp⟩

lemma smooth_torus (k : Type) [CommRing k] :
    Smooth (GmGroup k).alg.π :=
  inferInstanceAs (Smooth (Gm k).π)
lemma smooth [IsLocallyNoetherian (Sp k)] [Smooth Y.alg.π] :
    Smooth D.G.alg.π := by
  have := D.seq.smooth (smooth_torus _)
  rw [← D.p.alg.over]
  infer_instance

end Skein
end Depot

variable {K : Type} [Field K] {X Y : AGp (Sp K)} {B : Biext X Y} {x : X.ratPt}

def Row.skein (D : Row B x) : Depot.Skein B x :=
  ⟨D.G,D.i,D.p,D.rep,@D.law⟩

lemma Row.skein_ink (D : Row B x) {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp K).pt R}
    (z : D.G.pt s) : D.skein.ink z = D.ink z := rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
