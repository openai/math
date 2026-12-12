module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.RegularPair
public import OAI.NumberTheory.Transcendence.Deep.Et.Gen

/-!
# Recentering a valuation site

By changing scale and taking centers on the target of a pair, one gets
a geometric map into its valuation site. We show, if a morphism of pairs
lifts in this way in the opposite direction, that the resulting composite
is connected to the identity by a generization transformation.

This will allow working over the generic fiber in the absolute comparison.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

namespace ValPair

variable (w : ValPair)

@[implicit_reducible]
def widen (s : ValScale) : ValPair where
  K := w.K
  small := w.atScale s
  large := w.large
  le := s.le_large w

@[implicit_reducible]
def widenArrow (s : ValScale) : (w.widen s).arrow ⟶ w.arrow :=
  Arrow.homMk (𝟙 _) (Sp.map (w.includeSmall s)) (by
    change 𝟙 _ ≫ Sp.map w.incl = Sp.map (w.includeLarge s) ≫ _
    rw [Category.id_comp, ← Sp.map_comp]; rfl)

lemma left_pt_widenArrow (s : ValScale) {X : PairScheme} (g : w.arrow ⟶ X) :
    PairSide.left.pt (w.widenArrow s ≫ g) = PairSide.left.pt g :=
  Scheme.pt.ext (Category.id_comp _)

lemma right_pt_widenArrow (s : ValScale) {X : PairScheme} (g : w.arrow ⟶ X) :
    PairSide.right.pt (w.widenArrow s ≫ g) = (PairSide.right.pt g).map (w.includeSmall s) := rfl

lemma atScale_invert_eq (n : ℕ) (h : IsUnit (n : w.small)) :
    w.atScale (.invert n) = w.small := by
  apply le_antisymm _ (ValScale.small_le (.invert n) w)
  intro x hx
  obtain ⟨m, y, e⟩ := w.clear_invert n ⟨x, hx⟩
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (h.pow m)
  have hmul : (n : w.atScale (.invert n)) ^ m * w.includeSmall (.invert n) z = 1 := by
    simpa using congrArg (w.includeSmall (.invert n)) hz
  have he : (⟨x, hx⟩ : w.atScale (.invert n)) = w.includeSmall (.invert n) (y*z) := by
    rw [map_mul, ← e, mul_assoc, hmul, mul_one]
  have : x = (y*z : w.small) := congrArg Subtype.val he
  rw [this]
  exact (y*z : w.small).property

end ValPair

variable {X Y : PairScheme} {s : ValScale}

namespace ValPoint

@[implicit_reducible]
def widen (p : ValPoint X) (s : ValScale) : ValPoint X :=
  ⟨p.idx.widen s, p.idx.widenArrow s ≫ p.hom⟩

lemma widen_push (p : ValPoint X) (s : ValScale) (f : X ⟶ Y) :
    widen (p.push f) s = (widen p s).push f :=
  congrArg (OverPoint.mk (p.idx.widen s)) (Category.assoc ..).symm

private lemma widen_eq_aux (p : ValPoint X) (V : ValuationSubring p.idx.K)
    (hle : V ≤ p.idx.large) (h : V = p.idx.small) :
    let w : ValPair := {p.idx with small := V, le := hle}
    ∀ g : w.arrow ⟶ p.idx.arrow,
      g.left = 𝟙 _ →
      g.right = Sp.map (ValuationSubring.inclusion _ _ h.ge) →
      (⟨w, g ≫ p.hom⟩ : ValPoint X) = p := by
  subst V
  intro w g hl hr
  change g.right = Sp.map (RingHom.id _) at hr
  rw [Sp.map_id] at hr
  obtain rfl : g = 𝟙 p.idx.arrow := Arrow.hom_ext _ _ hl hr
  exact congrArg (OverPoint.mk _) (Category.id_comp _)

lemma widen_eq (p : ValPoint X) (h : p.idx.atScale s = p.idx.small) :
    p.widen s = p :=
  widen_eq_aux p _ (s.le_large _) h (p.idx.widenArrow s) rfl rfl

/-- The canonical generization to the widened valuation pair. -/
def widenGen (p : ValPoint X) (s : ValScale) : (ValSite X).Gen p (p.widen s) where
  on t := ⟨p.idx.widenArrow s ≫ t.hom, by rw [Category.assoc, t.fac]; rfl⟩
  nat _ _ := OverPoint.Lift.ext (Category.assoc ..).symm

open ValSite PairSide

lemma widenGen_on {U : (ValSite X).Obj} (p : ValPoint X) (s : ValScale)
    (t : (ValSite X).ptOver U p) :
    ((p.widenGen s).on t).hom = p.idx.widenArrow s ≫ t.hom := rfl

lemma widenGen_small (p : ValPoint X) (s : ValScale) :
    (p.widenGen s).actRing (small X) = p.idx.includeSmall s := by
  ext1 a
  obtain ⟨U, t, b, hb, rfl⟩ := right.exists_raw (p := p) a
  refine ((p.widenGen s).act_good (good_small b hb) t).trans ?_
  exact Scheme.pt.eval_map_of_reg (right.pt t.hom) (p.idx.includeSmall s) _ (hb _ trivial)

lemma widenGen_large (p : ValPoint X) (s : ValScale) :
    (p.widenGen s).actRing (large X) = .id _ := by
  ext1 a
  obtain ⟨U, t, b, hb, rfl⟩ := left.exists_raw (p := p) a
  refine ((p.widenGen s).act_good (left.ring_good b hb) t).trans ?_
  rw [widenGen_on, ValPair.left_pt_widenArrow]
  rfl

end ValPoint

namespace ValSite

open PairSide

@[implicit_reducible]
def wide (X : PairScheme) (s : ValScale) : ValPairSh (ValSite X) :=
  .of (fun p => p.idx.widen s) (atScale X s).sheets (large X).sheets (includeLarge X s).good

lemma widen_regular (X : PairScheme) (s : ValScale) :
    RegularPair (wide X s) (fun p => p.idx.widenArrow s ≫ p.hom) := by
  refine regularPair_iff.mpr ⟨?_, (regularCenter_small X).mapPts (includeSmall X s)⟩
  refine RegularCenter.of_goodPoints fun U => ?_
  exact ((regularCenter_large X).goodPoints U).congr (fun p _ => (p.idx.left_pt_widenArrow ..).symm)

@[implicit_reducible]
def widen (X : PairScheme) (s : ValScale) : Geom (ValSite X) (ValSite X) :=
  (widen_regular X s).geom

lemma widen_pt (s : ValScale) (p : ValPoint X) : widen X s p = p.widen s := rfl

lemma pull_wide (s : ValScale) (f : X ⟶ Y) :
    (wide Y s).pull (ValSite.map f) = wide X s :=
  ValPairSh.ext_left (fun _ => rfl) (heq_of_eq (pull_large f))

lemma natural_widen (s : ValScale) (f : X ⟶ Y) :
    (map f).comp (widen X s) = (widen Y s).comp (map f) :=
  (widen_regular X s).natural_geom (widen_regular Y s) _ _ (pull_wide s f)
    (fun p => (ValPoint.widen_push p s f).symm)

lemma widen_eq_id (h : ∀ p : ValPoint X, p.idx.atScale s = p.idx.small) :
    widen X s = Geom.id _ := by
  have e (p : ValPoint X) := p.widen_eq (h p)
  refine geom_ext e ?_
  rw [widen, RegularPair.geom_pairSh, ValPairSh.pull_id]
  exact ValPairSh.ext_left (fun p => congrArg OverPoint.idx (e p)) .rfl

def widenTrans (X : PairScheme) (s : ValScale) : (Geom.id _).Trans (widen X s) where
  app p := ValPoint.widenGen p s
  good U := by
    apply Sheets.Good.map
    apply ((widen_regular X s).geom_over_good _).mpr
    intro d
    cases d
    · exact (left.goodPoints U).congr fun p t => (p.idx.left_pt_widenArrow s t.hom).symm
    · exact (right.goodPoints U).map (includeSmall X s)

lemma widenTrans_app (s : ValScale) (p : ValPoint X) :
    (widenTrans X s).app p = p.widenGen s := rfl

end ValSite

/-- A map on left sides whose composite to the right admits centers. -/
structure Recenter (X : PairScheme) (s : ValScale) (Y : PairScheme) where
  left : X.left ⟶ Y.left
  hc : HasCenter X s (left ≫ Y.hom)

namespace Recenter

open ValSite
attribute [local implicit_reducible] ValPoint.largePt ValPoint.smallPt
variable (r : Recenter X s Y)

@[implicit_reducible]
def hom (p : ValPoint X) : (p.idx.widen s).arrow ⟶ Y :=
  Arrow.homMk (r.left.pt (ValPoint.largePt p)).hom (r.hc.pt p).hom
    (congrArg Scheme.pt.hom ((Scheme.pt.pt_comp ..).symm.trans (r.hc.spec p).symm))

lemma regular : RegularPair (wide X s) r.hom :=
  regularPair_iff.mpr ⟨(regularCenter_large X).post r.left, r.hc.regular⟩

@[implicit_reducible]
def geom : Geom (ValSite X) (ValSite Y) :=
  r.regular.geom

lemma geom_pt (p : ValPoint X) : r.geom p = ⟨p.idx.widen s, r.hom p⟩ := rfl

open PairSide in
private lemma ext_left [Y.right.IsSeparated] {w : ValPair} {g h : w.arrow ⟶ Y}
    (e : PairSide.left.pt g = PairSide.left.pt h) : g = h :=
  Arrow.hom_ext _ _ (congrArg Scheme.pt.hom e)
    (congrArg Scheme.pt.hom (show right.pt g = right.pt h from
      RegularCenter.map_injective w.incl w.incl_injective (by
        beta_reduce; rw [← w.pt_incl, ← w.pt_incl, e])))

lemma geom_post [X.right.IsSeparated] (f : Y ⟶ X) (h : r.left ≫ f.left = 𝟙 _) :
    (map f).comp r.geom = widen X s := by
  refine r.regular.geom_post_eq (widen_regular X s) f fun p => ext_left ?_
  rw [PairSide.pt_comp, ValPair.left_pt_widenArrow]
  change f.left.pt (r.left.pt (ValPoint.largePt p)) = _
  rw [← Scheme.pt.pt_comp, h, Scheme.pt.pt_id]
  rfl

lemma geom_pre (f : Y ⟶ X) (h : f.left ≫ r.left = 𝟙 _) :
    r.geom.comp (map f) = widen Y s := by
  refine geom_ext (fun p => ?_) ?_
  · have := r.hc.sep
    refine congrArg (OverPoint.mk _) (ext_left ?_)
    rw [ValPair.left_pt_widenArrow]
    change r.left.pt (f.left.pt (ValPoint.largePt p)) = _
    rw [← Scheme.pt.pt_comp, h, Scheme.pt.pt_id]
    rfl
  · rw [ValPairSh.pull_comp, geom, widen, r.regular.geom_pairSh, pull_wide,
      RegularPair.geom_pairSh]

end Recenter
end OAI.NumberTheory.Transcendence.Deep
