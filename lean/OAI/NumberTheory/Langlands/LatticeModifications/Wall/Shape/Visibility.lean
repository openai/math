module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VEcho
public import OAI.NumberTheory.Langlands.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ClosedMarkerAPI.ClosedLift

import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.Space.PointValues

import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
Visibility through fog.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open Filter

def Visible (a : ℕ) : Prop := ∀ i, BasicBound R.p R.k R.σ (S.profile i).word a

lemma visibility [BasicMarkAPI R.p R.k R.n R.E] : ∃ a, S.Visible a := by
  choose n hn using fun i => BasicMarkAPI.bound (p:=R.p) (k:=R.k) R.σ (S.profile i).word
  obtain ⟨a,ha⟩ := Finite.exists_le n
  exact ⟨a, fun i => (hn i).mono (ha i)⟩

variable [ClosedMarkerAPI R.p R.k R.n R.E] {a : ℕ}

lemma visible_mark [PerfectRing A R.p] [IsDomain A] (v : VClosed A) (ha : S.Visible a)
    (x : S.atlas ⊤ A) (i)
    (hb : point (S.fileSlot x i) ⊥ ∈ uAtlas.basic _ _ _ _ _) :
    ∃ g, ∃ h : S.Mark x i g, (marked.piece _ _ _ _ a).mem h.land := by
  obtain ⟨d,e⟩ := ClosedMarkerAPI.lift v (ha i) _ hb
  obtain ⟨g,h,t⟩ := S.exists_ticket x i d.1.1 e
  refine ⟨g,h,?_⟩
  unfold Mark.land
  rw [t,d.2]
  exact d.1.2.2

lemma visible_badge [PerfectRing A R.p] [IsDomain A] (v : VClosed A) (ha : S.Visible a)
    (x : S.atlas ⊤ A)
    (hb : ∀ i, point (S.fileSlot x i) ⊥ ∈ uAtlas.basic _ _ _ _ _) :
    ∃ b : Badge S A, b.data = x ∧ S.PoleBound b.pole a := by
  choose g h hh using fun i => S.visible_mark v ha x i (hb i)
  exact ⟨⟨x,g,h⟩,rfl,hh⟩

omit [ClosedMarkerAPI R.p R.k R.n R.E] in
lemma poleBound_iff [PerfectRing A R.p] (b : Badge S A) :
    S.PoleBound b.pole a ↔ ∀ i, (b.g i).Bounded a := by
  refine forall_congr' fun i => ?_
  rw [b.pole_land, marked.piece_mem, Mark.land_tgt, ← Lats.pt_std, ghostGauge.rat,
    MonoidHom.comp_apply, latSpace.ghost_pt, Lats.within_pt, Lats.within_ghost_iff]

variable [BasicMarkAPI R.p R.k R.n R.E]

lemma watch_field (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
    (x : S.atlas ⊤ (CommAlgCat.of R.k K)) : ∃ i : Inspector S _, i.x = x := by
  obtain ⟨a,ha⟩ := S.visibility
  let A := CommAlgCat.of R.k K
  have v : VClosed A := VClosed.field K
  have := ZeroCast.algebra R.k A R.p
  have := ZeroCast.charP A R.p
  have : PerfectRing A R.p := v.perfect R.p
  have aux (i) : ∃ g : R.RatGauge A, (point (S.fileSlot x i) ⊥ ∈ uAtlas.basic _ _ _ _ _) →
      S.Mark x i g := by
    by_cases hb : point (S.fileSlot x i) ⊥ ∈ uAtlas.basic _ _ _ _ _
    · obtain ⟨g,h,_⟩ := S.visible_mark v ha x i hb
      exact ⟨g, fun _ => h⟩
    · exact ⟨1,fun h => (hb h).elim⟩
  choose g hg using aux
  refine ⟨⟨x,fun f i _ => R.ratMap f (g i), ?_, ?_⟩,rfl⟩
  · intro B _ f i h
    cases subsingleton_or_nontrivial B
    · exact Subsingleton.elim _ _
    obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
    refine (hg i ?_).map f
    have := S.basic_of_markable _ i h P
    rwa [fileSlot, Hom.naturality, point_map, Subsingleton.elim (primeMap f P) ⊥] at this
  · rintro B C _ _ f f' _ rfl i h h'
    exact (R.ratMap_comp ..).symm


omit [BasicMarkAPI R.p R.k R.n R.E]

section
omit [ClosedMarkerAPI R.p R.k R.n R.E]

lemma badge_visible (b : Badge S A) (P : PrimeSpectrum A) (i) :
    point (S.fileSlot b.data i) P ∈ uAtlas.basic _ _ _ _ _ := by
  obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect R.p P
  rw [← point_map, fileSlot, ← Hom.naturality]
  exact S.basic_of_markable _ i ⟨_,(b.map φ).mark i⟩ _

lemma fileSlot_cross (h : S.Fits m l) (i) :
    S.run S.fits_max ≫ S.slot ⊤ i ≫ returnLeg.lower _ _ _ le_top =
      S.forget le_top ≫ S.run h ≫ S.slot m i := by
  rw [← Category.assoc (S.forget _), ← S.cross_run h S.fits_max le_top, Category.assoc]
  rfl

variable [MarkerAPI R.p R.k R.n R.E]

lemma basic_path (ha : S.Visible a) (h : S.Fits m l)
    (i) (hm : MarkRange.start (S.profile i).word a ≤ m)
    (x : S.atlas ⊤ A) (P) :
    point (S.fileSlot x i) P ∈ uAtlas.basic _ _ _ _ _ ↔
      ptMap (S.run h ≫ S.slot m i) (point ((S.forget le_top).app x) P) ∈ uAtlas.basic _ _ _ _ _ := by
  rw [← (ha i).preimage_basic hm le_top, Set.mem_preimage, ptMap_point, ptMap_point, fileSlot,
    ← comp_app, Category.assoc, fileSlot_cross S h]
  rfl

lemma fog_subset_basic (ha : S.Visible a) (h : S.Fits m l)
    (i) (hm : MarkRange.start (S.profile i).word a ≤ m) :
    S.fog l ⊆ ptMap (S.run h ≫ S.slot m i) ⁻¹' uAtlas.basic _ _ _ _ _ := by
  have r := MarkRange.start_iff.mpr hm
  apply GD.hull_min
  · rintro _ ⟨A,b,P,rfl⟩
    exact (S.basic_path ha h i hm _ _).mp (S.badge_visible b P i)
  · apply IsClosed.preimage (continuous_ptMap _)
    rw [(ha i).basic_eq r]
    exact (MarkerAPI.piece_branch r).finiteMap.universallyClosed.isClosedMap.isClosed_range
  · apply GD.Stable.preimage _ ((S.runMap h).trans (S.slotMap m i))
    rw [(ha i).basic_eq r]
    exact (uBranch.equivariant_piece R.p R.k R.σ r (S.room _ i)).relative.cart.range

end

variable [MarkerAPI R.p R.k R.n R.E]

lemma clear_high (ha : S.Visible a) :
    ∃ l₀ : ℕ, ∀ l : ℕ∞, (l₀ : ℕ∞) ≤ l → S.Clear l a := by
  obtain ⟨q,hq⟩ := (Eon.high_valid S a).exists
  refine ⟨q.l,?_⟩
  intro l hl A _ v y hy
  have h : S.Fits q.m l := ⟨hq.fits.1,hq.fits.2.trans hl⟩
  have := v.domain
  obtain ⟨b,e,bg⟩ := S.visible_badge v ha y fun i =>
    (S.basic_path ha h i (hq.safe i).start_le _ _).mpr
      (S.fog_subset_basic ha h i (hq.safe i).start_le (hy ⊥))
  exact ⟨b,e,(S.poleBound_iff b).mp bg⟩

omit [MarkerAPI R.p R.k R.n R.E] in
lemma visible_replace [PerfectRing A R.p] (ha : S.Visible a) (v : VClosed A) (b : Badge S A) :
    ∃ c : Badge S A, c.data = b.data ∧ S.PoleBound c.pole a := by
  have := v.domain
  exact S.visible_badge v ha _ (S.badge_visible b ⊥)

lemma align_uniform [S.Tidy] [PointMarkerAPI R.p R.k R.n R.E]
    (ha : S.Visible a) (l : ℕ) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
      (b : Badge S (CommAlgCat.of R.k K))
      (x : S.atlas ⊤ (CommAlgCat.of R.k K)),
      (S.forget le_top).app x = b.low m →
      ∃ a, ∃ h : Actor.Fits a 0, h.act b.data = x ∧ Actor.lower (m := l) le_top a = 1 := by
  obtain ⟨q,h⟩ := (Eon.high_snug S a l).exists
  refine ⟨q.l,?_⟩
  intro K _ _ _ b x
  have v := VClosed.field K
  have := ZeroCast.algebra R.k K R.p
  have := ZeroCast.charP K R.p
  have := v.perfect R.p
  obtain ⟨c,e,hc⟩ := S.visible_replace ha (VClosed.field K) b
  rw [Badge.low, ← e]
  exact h.align hc x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
