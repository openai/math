module

public import OAI.NumberTheory.Langlands.AG.DimAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Isthmus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valley
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
Closed orbit relation over the fog at sufficiently high levels.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Filter Set

namespace CapePair

open Langlands

section
variable {k : Type} [Field k] {X : Space k} (G : GD X)

def pair : G.arr ⟶ X ×ₛ X := prod.lift G.src G.tgt

def trace (s : Set X.Pt) : Set (X ×ₛ X).Pt :=
  ptMap (pair G) '' (ptMap G.src ⁻¹' s)

def left (x : X (baseAlg k)) : X ⟶ X ×ₛ X :=
  prod.lift (toPt _ ≫ (ptIso k).hom ≫ ofPoint x) (𝟙 X)

lemma left_app {A : CommAlgCat k} (x : X (baseAlg k)) (y : X A) :
    (left x).app y = (X.map (fromBase A) x,y) := rfl

lemma stable (s : Set X.Pt) (x : X (baseAlg k)) :
    G.Stable (ptMap (left x) ⁻¹' trace G s) := by
  have main (q : G.arr.Pt) (h : ptMap (G.src ≫ left x) q ∈ trace G s) :
      ptMap (G.tgt ≫ left x) q ∈ trace G s := by
    obtain ⟨p,hp,e⟩ := h
    obtain ⟨z,rfl,rfl⟩ := (pb.isPullback ..).exists_pt p q e
    induction z using Pt.inductionOn with | point A a r =>
    rw [ptMap_point] at hp
    rw [ptMap_point,ptMap_point]
    let b := G.comp a.val.1 a.val.2 (congrArg Prod.snd a.property)
    refine ⟨point b r,?_,?_⟩
    · rw [mem_preimage,ptMap_point] at *
      erw [G.src_comp]; exact hp
    · rw [ptMap_point,comp_app,left_app]
      have t : G.src.app b = X.map (fromBase A) x :=
        (G.src_comp ..).trans (congrArg Prod.fst a.property)
      exact congrArg (fun v => point v r) (Prod.ext t (G.tgt_comp ..))
  simp only [ptMap_comp] at main
  intro q
  refine ⟨main q, ?_⟩
  induction q using Pt.inductionOn with | point A a r =>
  simpa only [mem_preimage,ptMap_point,G.tgt_inv,G.src_inv] using main (point (G.inv.app a) r)

set_option backward.isDefEq.respectTransparency.types false in
lemma fiber (s : Set X.Pt) (c : IsClosed (trace G s))
    (x : X (baseAlg k)) (hx : point x ⊥ ∈ s) :
    ptMap (left x) ⁻¹' trace G s = G.hull {point x ⊥} := by
  apply Subset.antisymm
  · rintro y ⟨a,_,e⟩
    have fst : ptMap G.src a = point x ⊥ := by
      rw [show G.src = pair G ≫ prod.fst from rfl,ptMap_comp,e]
      induction y using Pt.inductionOn with | point A b r =>
      rw [ptMap_point,left_app,ptMap_point]
      exact (point_map ..).trans (congrArg _ (Subsingleton.elim ..))
    have snd : ptMap G.tgt a = y := by
      rw [show G.tgt = pair G ≫ prod.snd from rfl,ptMap_comp,e,← ptMap_comp]
      exact ptMap_id _
    rw [← snd, ← G.stable_hull _ a,fst]
    exact G.mem_hull_singleton _
  · refine GD.hull_min (singleton_subset_iff.mpr ?_)
      (c.preimage (continuous_ptMap _)) (stable G s x)
    rw [mem_preimage,ptMap_point,left_app,fromBase_baseAlg,X.map_id]
    refine ⟨point (G.id.app x) ⊥,?_,?_⟩
    · rwa [mem_preimage,ptMap_point,G.src_id]
    · rw [ptMap_point]
      exact congrArg (fun v => point v ⊥) (Prod.ext (G.src_id _) (G.tgt_id _))

lemma carries (s : Set X.Pt) (x : X (baseAlg k)) (a : G.arr (baseAlg k))
    (h : point (X:= X ×ₛ X) (x,G.src.app a) ⊥ ∈ trace G s) :
    point (X:= X ×ₛ X) (x,G.tgt.app a) ⊥ ∈ trace G s := by
  have t := (stable G s x (point a ⊥)).mp
  simp only [mem_preimage,ptMap_point,left_app,fromBase_baseAlg,X.map_id] at t
  exact t h

end

open Shape

variable {R : Roster} (S : Shape R)
    [ChartDimAPI R.k] [CourtyardAPI R.k] [S.Store] [S.Tidy] [S.OrbitLaw]

lemma closed (kin : Badge.ConstantJ R) :
    ∀ᶠ l : ℕ in atTop, IsClosed (trace (S.gd l) (S.fog l)) := by
  obtain ⟨a,n,h⟩ := OrbitLaw.clear (S:=S)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop n,S.poleClear kin] with l pos ge hl
  have ca := S.atlas_pqp l
  have := (ca.prod ca).qcSepScheme
  have rep : PQPRep (S.gd l).src := Reframe.src_pqpRep _ _
  have cb := (rep (IsPullback.of_horiz_isIso (fst:=𝟙 _) (snd:=(S.gd l).src)
    (g:=𝟙 _) ⟨by simp⟩) ca).charted
  have := cb.noetherian
  have := cb.quasiSober
  refine Valley.closes _ ((S.isClosed_fog l).preimage (continuous_ptMap _)) ?_
  intro K _ _ _ u hu V _ v φ hi z e
  have := v.domain
  have := charP_of_injective_ringHom (algebraMap R.k V).injective R.p
  have := charP_of_injective_ringHom (algebraMap R.k K).injective R.p
  have := v.perfect R.p
  rw [mem_preimage] at hu
  have hv := (S.stable_fog _ _).mp hu
  rw [ptMap_point] at hu hv
  have p : primeMap φ ⊥ = ⊥ := by
    ext t
    change φ.hom t = 0 ↔ t = 0
    rw [← hi.eq_iff (b:=0),map_zero]
  have src : (S.atlas l).map φ z.1 = (S.gd l).src.app u := congrArg Prod.fst e
  have tgt : (S.atlas l).map φ z.2 = (S.gd l).tgt.app u := congrArg Prod.snd e
  rw [← src,point_map,p] at hu
  rw [← tgt,point_map,p] at hv
  have pos : 0 < (l : ℕ∞) := by exact_mod_cast pos
  have cl : S.Clear l a := h l (by exact_mod_cast ge)
  obtain ⟨b,hb⟩ := S.clears_badge pos cl v _ hu
  obtain ⟨c,hc⟩ := S.clears_badge pos cl v _ hv
  obtain ⟨w,ws,wt⟩ := S.clears_to_ring hl φ hi b c u
    (by rw [Badge.low_map,hb,src]) (by rw [Badge.low_map,hc,tgt])
  refine ⟨point w (IsLocalRing.closedPoint _),?_,?_⟩
  · rw [mem_preimage,ptMap_point,ws]
    exact S.mem_fog _ b _
  · have q : (pair _).app w = z := Prod.ext (ws.trans hb) (wt.trans hc)
    rw [ptMap_point,q]

lemma banners (kin : Badge.ConstantJ R) :
    ∀ᶠ l : ℕ in atTop, ∃ Z : Set (S.atlas l ×ₛ S.atlas l).Pt, IsClosed Z ∧
    (∀ (x y : S.atlas l (baseAlg R.k)) (a : S.Actor l (baseAlg R.k)) (ha : a.Fits 0),
      point (X:= _ ×ₛ _) (x,y) ⊥ ∈ Z → point (X:= _ ×ₛ _) (x,ha.act y) ⊥ ∈ Z) ∧
    ∀ b : Badge S (baseAlg R.k), ptMap (left (b.low l)) ⁻¹' Z =
      (S.gd l).hull {point (b.low l) ⊥} := by
  filter_upwards [closed S kin] with l hl
  exact ⟨_,hl,fun x y a ha => carries (S.gd l) _ x ⟨y,a,ha⟩,
    fun b => fiber _ _ hl _ (S.mem_fog _ b _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CapePair
