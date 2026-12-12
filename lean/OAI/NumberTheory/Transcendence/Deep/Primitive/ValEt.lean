module

public import OAI.NumberTheory.Transcendence.Deep.Et.ToZar
public import OAI.NumberTheory.Transcendence.Deep.Primitive.CenterEt
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Centers
public import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Étale maps from valuation sites

For a scheme pair X = (X.left → X.right), we construct the geometric maps

* `ValSite.left`, to the étale site on X.left;
* `ValSite.right`, to the étale site on X.right.

There is a transformation comparing the two maps to the étale site on
X.right. More generally, any `HasCenter` gives a map to an étale site,
with a transformation comparing it to the left role.

We also record maps on rings, naturality, and versions for diagrams.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep

theorem IsAIC.strictHenselian {R : Type*} [CommRing R] [IsLocalRing R] (h : IsAIC R) :
    StrictHenselian R where
  toHenselianLocalRing := h.henselianLocalRing
  sepClosed := by have := h.residueField; infer_instance

theorem strictHenselian_val {K : Type*} [Field K] [IsAlgClosed K] (V : ValuationSubring K) :
    StrictHenselian V :=
  (IsAIC.of_isIntegrallyClosedIn ((IsAIC.iff_isAlgClosed K).mpr inferInstance)).strictHenselian

variable {X X' : PairScheme} {Y Y' Z : Scheme.{0}}
variable {s t : ValScale}

namespace ValPair

instance (w : ValPair) : StrictHenselian w.large := strictHenselian_val _
instance (w : ValPair) : StrictHenselian w.small := strictHenselian_val _
instance (w : ValPair) (s : ValScale) : StrictHenselian (w.atScale s) := strictHenselian_val _

end ValPair

open ValSite

instance (p : (ValSite X).pt) : StrictHenselian (large X p) := strictHenselian_val _
instance (p : (ValSite X).pt) : StrictHenselian (small X p) := strictHenselian_val _
instance (p : (ValSite X).pt) : StrictHenselian (atScale X s p) := strictHenselian_val _

/-- A regular choice of centers. This auxiliary structure allows us to
treat the tautological centers and those coming from `HasCenter`
uniformly (e.g. in the naturality properties). -/
@[ext] structure ValCenter (X : PairScheme) (s : ValScale) (Y : Scheme.{0}) where
  pt : ∀ p : ValPoint X, Y.pt (p.idx.atScale s)
  regular : RegularCenter (atScale X s) pt

namespace ValCenter

variable (c : ValCenter X s Y)

@[implicit_reducible]
def et : Geom (ValSite X) (EtSite Y) :=
  c.regular.et

def ring : RingSh.Map c.et (EtO Y) (atScale X s) :=
  c.regular.etRing

lemma et_pt (p : ValPoint X) : c.et p = (c.pt p).etPoint := rfl

lemma ring_stalk (p : ValPoint X) : c.ring p = (c.pt p).etEval := rfl

instance (p : (ValSite X).pt) : IsLocalHom (c.ring p) :=
  inferInstanceAs (IsLocalHom (c.pt p).etEval)

def post (g : Y ⟶ Z) : ValCenter X s Z :=
  ⟨fun p => g.pt (c.pt p), c.regular.post g⟩

lemma post_et (g : Y ⟶ Z) :
    (c.post g).et = (EtSite.map g).comp c.et :=
  (c.regular.et_post g).symm

lemma post_ring (g : Y ⟶ Z) (a : (EtO Z).Raw) :
    (c.post g).ring.rawMap a = c.ring.rawMap ((EtO.map g).rawMap a) :=
  (c.regular.etRing_post g a).symm

lemma natural (c' : ValCenter X' s Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ p, g.pt (c.pt p) = c'.pt (p.push f)) :
    (EtSite.map g).comp c.et = c'.et.comp (map f) := by
  have hloc (p) : StrictHenselian ((map f).pullRing (atScale X' s) p) := strictHenselian_val _
  unfold et
  rw [RegularCenter.et_post, RegularCenter.et_pull]
  refine RegularCenter.et_congr _ _ ?_ (fun p => heq_of_eq (h p))
  unfold Geom.pullRing atScale
  congr 1
  exact (pull_atScale s f).symm

lemma natural_ring (c' : ValCenter X' s Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ p, g.pt (c.pt p) = c'.pt (p.push f)) (a : (EtO Y').Raw) :
    c.ring.rawMap ((EtO.map g).rawMap a) = (scaleMap s f).rawMap (c'.ring.rawMap a) :=
  funext fun p => (c.pt p).etEval_map g _ (h p) a

section ChangeScale

variable (d : ValCenter X t Y) (hst : s ≤ t)

def Compatible : Prop :=
  ∀ p, (c.pt p).map (p.idx.inclScale hst) = d.pt p

variable (h : c.Compatible d hst)

include h in
def trans : c.et.Trans d.et :=
  c.regular.etTrans d.regular (inclScale X hst) h

lemma trans_app (p : ValPoint X) :
    (c.trans d hst h).app p = Scheme.pt.etGen _ _ _ (h p) := rfl

lemma trans_ring (p : ValPoint X) (a : EtO Y (c.et p)) :
    d.ring p (((c.trans d hst h).app p).actRing (EtO Y) a)
      = p.idx.inclScale hst (c.ring p a) :=
  c.regular.etRing_trans d.regular (inclScale X hst) h p a

lemma trans_send (c' : ValCenter X' s Y') (d' : ValCenter X' t Y')
    (h' : c'.Compatible d' hst) (f : X ⟶ X') (g : Y ⟶ Y')
    (hc : ∀ p, g.pt (c.pt p) = c'.pt (p.push f))
    (hd : ∀ p, g.pt (d.pt p) = d'.pt (p.push f))
    (p : ValPoint X)
    (e : EtSite.map g (c.et p) = c'.et (p.push f))
    (e' : EtSite.map g (d.et p) = d'.et (p.push f)) :
    ((c.trans d hst h).app p).send (EtSite.map g) _ _ e e' =
      (c'.trans d' hst h').app (p.push f) :=
  Scheme.pt.etGen_send _ _ _ (h p) g _ _ (h' (p.push f)) (hc p) (hd p) e e'

end ChangeScale

@[implicit_reducible]
def left (X : PairScheme) : ValCenter X .large X.left :=
  ⟨ValPoint.largePt, regularCenter_large X⟩

@[implicit_reducible]
def right (X : PairScheme) : ValCenter X .small X.right :=
  ⟨ValPoint.smallPt, regularCenter_small X⟩

end ValCenter

namespace ValSite

/-- Étale site map using the large valuation. -/
@[implicit_reducible]
def left (X : PairScheme) : Geom (ValSite X) (EtSite X.left) :=
  (ValCenter.left X).et

/-- Étale site map using the small valuation. -/
@[implicit_reducible]
def right (X : PairScheme) : Geom (ValSite X) (EtSite X.right) :=
  (ValCenter.right X).et

lemma left_pt (p : ValPoint X) : left X p = p.largePt.etPoint := rfl

lemma right_pt (p : ValPoint X) : right X p = p.smallPt.etPoint := rfl

lemma zar_left (X : PairScheme) :
    (EtSite.zar _).comp (left X) = (regularCenter_large X).geom :=
  (regularCenter_large X).zar_et

lemma zar_right (X : PairScheme) :
    (EtSite.zar _).comp (right X) = (regularCenter_small X).geom :=
  (regularCenter_small X).zar_et

lemma natural_left (f : X ⟶ X') :
    (EtSite.map f.left).comp (left X) = (left X').comp (map f) :=
  (ValCenter.left X).natural (ValCenter.left X') f f.left fun _ => rfl

lemma natural_right (f : X ⟶ X') :
    (EtSite.map f.right).comp (right X) = (right X').comp (map f) :=
  (ValCenter.right X).natural (ValCenter.right X') f f.right fun _ => rfl

def leftRing (X : PairScheme) : RingSh.Map (left X) (EtO _) (large X) :=
  (regularCenter_large X).etRing

def rightRing (X : PairScheme) : RingSh.Map (right X) (EtO _) (small X) :=
  (regularCenter_small X).etRing

lemma leftRing_stalk (p : ValPoint X) : leftRing X p = p.largePt.etEval := rfl

lemma rightRing_stalk (p : ValPoint X) : rightRing X p = p.smallPt.etEval := rfl

instance (p : (ValSite X).pt) : IsLocalHom (leftRing X p) :=
  inferInstanceAs (IsLocalHom (ValPoint.largePt p).etEval)
instance (p : (ValSite X).pt) : IsLocalHom (rightRing X p) :=
  inferInstanceAs (IsLocalHom (ValPoint.smallPt p).etEval)

lemma natural_leftRing (f : X ⟶ X') (a : (EtO X'.left).Raw) (p : ValPoint X) :
    (leftRing X).rawMap ((EtO.map f.left).rawMap a) p =
      (leftRing X').rawMap a (p.push f) :=
  p.largePt.etEval_map f.left _ rfl a

lemma natural_rightRing (f : X ⟶ X') (a : (EtO X'.right).Raw) (p : ValPoint X) :
    (rightRing X).rawMap ((EtO.map f.right).rawMap a) p =
      (rightRing X').rawMap a (p.push f) :=
  p.smallPt.etEval_map f.right _ rfl a

end ValSite

namespace HasCenter

variable {j : X.left ⟶ Y} {j' : X'.left ⟶ Y'} (h : HasCenter X s j)

@[implicit_reducible]
def valCenter : ValCenter X s Y := ⟨h.pt, h.regular⟩

@[implicit_reducible]
def et : Geom (ValSite X) (EtSite Y) :=
  h.valCenter.et

def etRing : RingSh.Map h.et (EtO Y) (atScale X s) :=
  h.valCenter.ring

lemma et_pt (p : ValPoint X) : h.et p = (h.pt p).etPoint := rfl

lemma zar_et : (EtSite.zar Y).comp h.et = h.geom := h.regular.zar_et

lemma etRing_stalk (p : ValPoint X) : h.etRing p = (h.pt p).etEval := rfl

instance (p : (ValSite X).pt) : IsLocalHom (h.etRing p) :=
  inferInstanceAs (IsLocalHom (h.pt p).etEval)

lemma natural_et (h' : HasCenter X' s j') (f : X ⟶ X') (g : Y ⟶ Y')
    (w : j ≫ g = f.left ≫ j') :
    (EtSite.map g).comp h.et = h'.et.comp (map f) :=
  h.valCenter.natural h'.valCenter f g (h.natural h' f g w)

lemma natural_etRing (h' : HasCenter X' s j') (f : X ⟶ X') (g : Y ⟶ Y')
    (w : j ≫ g = f.left ≫ j') (a : (EtO Y').Raw) :
    h.etRing.rawMap ((EtO.map g).rawMap a) =
      (scaleMap s f).rawMap (h'.etRing.rawMap a) :=
  h.valCenter.natural_ring h'.valCenter f g (h.natural h' f g w) a

lemma et_large (h : HasCenter X .large j) :
    h.et = (EtSite.map j).comp (left X) := by
  have e : h.valCenter = (ValCenter.left X).post j := by
    apply ValCenter.ext
    exact funext fun p => (Scheme.pt.map_id _).symm.trans (h.spec p)
  rw [et, e]
  exact (ValCenter.left X).post_et j

lemma et_small (h : HasCenter X .small j) (g : X.right ⟶ Y) (w : j = X.hom ≫ g) :
    h.et = (EtSite.map g).comp (right X) := by
  have e : h.valCenter = (ValCenter.right X).post g := by
    apply ValCenter.ext
    refine funext fun p => (h.eq_pt p (g.pt p.smallPt) ?_).symm
    rw [← Scheme.pt.pt_map, ← ValPoint.compat_pt, ← Scheme.pt.pt_comp, ← w]
  rw [et, e]
  exact (ValCenter.right X).post_et g

def etChange (h' : HasCenter X t j) (hst : s ≤ t) : h.et.Trans h'.et :=
  h.valCenter.trans h'.valCenter hst (h.changeScale h' hst)

lemma etChange_app (h' : HasCenter X t j) (hst : s ≤ t) (p : ValPoint X) :
    (h.etChange h' hst).app p = Scheme.pt.etGen _ _ _ (h.changeScale h' hst p) := rfl

lemma etChange_ring (h' : HasCenter X t j) (hst : s ≤ t)
    (p : ValPoint X) (a : EtO Y (h.et p)) :
    h'.etRing p (((h.etChange h' hst).app p).actRing (EtO Y) a)
      = p.idx.inclScale hst (h.etRing p a) :=
  h.valCenter.trans_ring h'.valCenter hst (h.changeScale h' hst) p a

end HasCenter

/-! ## Specialization -/

namespace ValCenter

variable (c : ValCenter X s Y) (j : X.left ⟶ Y)
variable (h : c.Compatible ((left X).post j) s.le_large)

def etSpecialization :
    c.et.Trans ((EtSite.map j).comp (ValSite.left X)) :=
  (c.trans _ s.le_large h).cast rfl ((left X).post_et j)

lemma etSpecialization_app (p : ValPoint X) :
    (c.etSpecialization j h).app p =
      (Scheme.pt.etGen _ _ _ (h p)).cast rfl (Scheme.pt.etPoint_pt j p.largePt) :=
  Geom.Trans.cast_app ..

lemma etSpecialization_send (c' : ValCenter X' s Y') (j' : X'.left ⟶ Y')
    (h' : c'.Compatible ((left X').post j') s.le_large)
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g = f.left ≫ j')
    (hc : ∀ p, g.pt (c.pt p) = c'.pt (p.push f))
    (p : ValPoint X)
    (e : EtSite.map g (c.et p) = c'.et (p.push f))
    (e' : EtSite.map g (EtSite.map j (ValSite.left X p)) =
      EtSite.map j' (ValSite.left X' (p.push f))) :
    ((c.etSpecialization j h).app p).send (EtSite.map g) _ _ e e' =
      (c'.etSpecialization j' h').app (p.push f) := by
  let d := (left X).post j
  let d' := (left X').post j'
  have hd (q : ValPoint X) : g.pt (d.pt q) = d'.pt (q.push f) := by
    change g.pt (j.pt q.largePt) = _
    rw [← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp]
    rfl
  have ed : EtSite.map g (d.et p) = d'.et (p.push f) :=
    congrArg (fun k => k p) (d.natural d' f g hd)
  let q := p.push f
  let τ := (c.trans d s.le_large h).app p
  have a : d.et p = ((EtSite.map j).comp (ValSite.left X)).pt p :=
    congrArg (fun k : Geom (ValSite X) (EtSite Y) => k.pt p) ((left X).post_et j)
  have b : d'.et q = ((EtSite.map j').comp (ValSite.left X')).pt q :=
    congrArg (fun k : Geom (ValSite X') (EtSite Y') => k.pt q) ((left X').post_et j')
  rw [etSpecialization, etSpecialization, Geom.Trans.cast_app, Geom.Trans.cast_app]
  have left := τ.cast_send rfl a (EtSite.map g) _ _ e e'
  have right := τ.send_cast (EtSite.map g) _ _ _ _ e ed rfl b
  exact left.trans (right.symm.trans
    (congrArg (fun v => v.cast rfl b) (c.trans_send d s.le_large h c' d' h' f g hc hd p e ed)))

private lemma cast_ring {S : Site} {T : Site} {f g g' : Geom S T}
    (τ : f.Trans g) (e : g = g') (p : S.pt)
    {A : RingSh T} {B : RingSh S} (m : RingSh.Map g A B) (m' : RingSh.Map g' A B)
    (h : ∀ s, m.rawMap s = m'.rawMap s) (a : A (f p)) :
    m' p (((τ.cast rfl e).app p).actRing A a) = m p ((τ.app p).actRing A a) := by
  subst g'
  rw [RingSh.Map.ext_raw h]
  rfl

lemma etSpecialization_ring (p : ValPoint X) (a : EtO Y (c.et p)) :
    leftRing X p (EtO.map j (ValSite.left X p)
      (((c.etSpecialization j h).app p).actRing (EtO Y) a)) =
      p.idx.includeLarge s (c.ring p a) :=
  (cast_ring _ _ _ ((left X).post j).ring ((left X).ring.comp (EtO.map j))
     ((left X).post_ring j) _).trans
    (c.trans_ring _ s.le_large h p a)

end ValCenter

namespace HasCenter

variable {j : X.left ⟶ Y} (h : HasCenter X s j)

/-- Specialization comparing the map to the étale site by centers
with the map using the large valuation. -/
def etTrans : h.et.Trans ((EtSite.map j).comp (left X)) :=
  h.valCenter.etSpecialization j h.spec

lemma etTrans_app (p : ValPoint X) :
    h.etTrans.app p =
      (Scheme.pt.etGen _ _ _ (h.spec p)).cast rfl (Scheme.pt.etPoint_pt j p.largePt) :=
  h.valCenter.etSpecialization_app j h.spec p

lemma etTrans_ring (p : ValPoint X) (a : EtO Y (h.et p)) :
    leftRing X p (EtO.map j (left X p) ((h.etTrans.app p).actRing (EtO Y) a)) =
      p.idx.includeLarge s (h.etRing p a) :=
  h.valCenter.etSpecialization_ring j h.spec p a

end HasCenter

namespace ValSite

/-- Specialization between the étale site maps given by the two roles. -/
def etTrans (X : PairScheme) : (right X).Trans ((EtSite.map X.hom).comp (left X)) :=
  (ValCenter.right X).etSpecialization X.hom fun p => p.compat_pt.symm

lemma etTrans_app (p : ValPoint X) :
    (etTrans X).app p =
      (Scheme.pt.etGen _ _ _ p.compat_pt.symm).cast rfl (Scheme.pt.etPoint_pt X.hom p.largePt) :=
  (ValCenter.right X).etSpecialization_app X.hom (fun p => p.compat_pt.symm) p

lemma etTrans_ring (p : ValPoint X) (a : EtO X.right (right X p)) :
    leftRing X p (EtO.map X.hom (left X p) (((etTrans X).app p).actRing (EtO X.right) a)) =
      p.idx.incl (rightRing X p a) :=
  (ValCenter.right X).etSpecialization_ring X.hom (fun p => p.compat_pt.symm) p a

end ValSite

/-! ## Diagrams -/

@[implicit_reducible]
def valLeft : valSites.Map (etSites.pre Arrow.leftFunc) where
  app := left
  naturality := natural_left

@[implicit_reducible]
def valRight : valSites.Map (etSites.pre Arrow.rightFunc) where
  app := right
  naturality := natural_right

lemma valLeft_app (X) : valLeft.app X = left X := rfl

lemma valRight_app (X) : valRight.app X = right X := rfl

def valEtTrans : valRight.Trans ((etSites.preMap Arrow.leftToRight).comp valLeft) where
  app := ValSite.etTrans
  natural {X X'} f p :=
    ValCenter.etSpecialization_send (ValCenter.right X) X.hom (fun q => q.compat_pt.symm)
      (ValCenter.right X') X'.hom (fun q => q.compat_pt.symm)
      f f.right (Arrow.w f).symm (fun _ => rfl) p _ _

lemma valEtTrans_app (X) : valEtTrans.app X = ValSite.etTrans X := rfl

end OAI.NumberTheory.Transcendence.Deep

namespace OAI.NumberTheory.Transcendence.Deep.Centers

variable {I : Type*} [Category* I] {J : Type*} [Category* J]
variable {X X' : J ⥤ PairScheme} {Y Y' : J ⥤ Scheme.{0}} {s t : ValScale}
variable (c : Centers X s Y)

@[implicit_reducible]
def et : (valSites.pre X).Map (etSites.pre Y) where
  app i := (c.hc i).et
  naturality {i k} f := (c.hc i).natural_et (c.hc k) _ _ (c.comm f)

lemma et_app (i) : c.et.app i = (c.hc i).et := rfl

lemma zar_et : (etToZar.pre Y).comp c.et = c.zar :=
  Sites.Map.ext (funext fun i => (c.hc i).zar_et)

def etTrans : c.et.Trans ((etSites.preMap c.arr).comp (valLeft.pre X)) where
  app i := (c.hc i).etTrans
  natural {i k} f p :=
    ValCenter.etSpecialization_send (c.hc i).valCenter (c.j i) (c.hc i).spec
      (c.hc k).valCenter (c.j k) (c.hc k).spec (X.map f) (Y.map f) (c.comm f)
      ((c.hc i).natural (c.hc k) _ _ (c.comm f)) p _ _

lemma etTrans_app (i) : c.etTrans.app i = (c.hc i).etTrans := rfl

def etChange (hst : s ≤ t) : c.et.Trans (c.bigger hst).et where
  app i := (c.hc i).etChange ((c.bigger hst).hc i) hst
  natural {i k} f p :=
    let d := c.bigger hst
    ValCenter.trans_send (c.hc i).valCenter (d.hc i).valCenter hst
      ((c.hc i).changeScale (d.hc i) hst) (c.hc k).valCenter (d.hc k).valCenter
      ((c.hc k).changeScale (d.hc k) hst) (X.map f) (Y.map f)
      ((c.hc i).natural (c.hc k) _ _ (c.comm f))
      ((d.hc i).natural (d.hc k) _ _ (d.comm f)) p _ _

lemma etChange_app (hst : s ≤ t) (i) :
    (c.etChange hst).app i = (c.hc i).etChange ((c.bigger hst).hc i) hst := rfl

lemma reindex_et (F : I ⥤ J) : (c.reindex F).et = c.et.pre F := rfl

lemma reindex_etTrans (F : I ⥤ J) : (c.reindex F).etTrans = c.etTrans.restrict F := rfl

lemma natural_et (c' : Centers X' s Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (w : ∀ i, c.j i ≫ g.app i = (f.app i).left ≫ c'.j i) :
    (etSites.preMap g).comp c.et = c'.et.comp (valSites.preMap f) :=
  Sites.Map.ext (funext fun i => (c.hc i).natural_et (c'.hc i) _ _ (w i))

lemma natural_et_left (c' : Centers X' s Y) (f : X ⟶ X')
    (w : ∀ i, c.j i = (f.app i).left ≫ c'.j i) :
    c.et = c'.et.comp (valSites.preMap f) := by
  simpa using c.natural_et c' f (𝟙 Y) (by simpa using w)

lemma natural_et_right (c' : Centers X s Y') (g : Y ⟶ Y')
    (w : ∀ i, c.j i ≫ g.app i = c'.j i) :
    (etSites.preMap g).comp c.et = c'.et := by
  simpa using c.natural_et c' (𝟙 X) g (by simpa using w)

lemma pull_et (f : X' ⟶ X) : (c.pull f).et = c.et.comp (valSites.preMap f) :=
  (c.pull f).natural_et_left c f (fun _ => rfl)

lemma et_large (c : Centers X .large Y) :
    c.et = (etSites.preMap c.arr).comp (valLeft.pre X) :=
  Sites.Map.ext (funext fun i => (c.hc i).et_large)

lemma et_small (c : Centers X .small Y) (g : X ⋙ Arrow.rightFunc ⟶ Y)
    (w : ∀ i, c.j i = (X.obj i).hom ≫ g.app i) :
    c.et = (etSites.preMap g).comp (valRight.pre X) :=
  Sites.Map.ext (funext fun i => (c.hc i).et_small _ (w i))

end OAI.NumberTheory.Transcendence.Deep.Centers
