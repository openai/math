module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Torsor
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
import OAI.NumberTheory.Langlands.AG.Geom

/-!
# Equalizer loci for comparing and extending torsors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Langlands
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory Langlands.AG Space


/-- Elementary geometry interface. -/
class Gates : Prop where
  diag {X Y : Spc} {π : Y ⟶ X} : Etale π → OpenImm (Space.diagonal π)
  probe {Z : Spc} (z : Z.Pt) : ∃ (K : GeoFld) (q : spec K ⟶ Z), ∃ x, ptMap q x = z

variable {X Y W : Spc} (π : Y ⟶ X)

namespace Gate
variable (t u : W ⟶ Y) (w : t ≫ π = u ≫ π)

/-- Coincidence locus. -/
def locus (w : t ≫ π = u ≫ π) : Set W.Pt :=
  ptMap (pb.lift t u w) ⁻¹' Set.range (ptMap (Space.diagonal π))

lemma mem_of {Z : Spc} (q : Z ⟶ W) (e : q ≫ t = q ≫ u) (x) :
    ptMap q x ∈ locus π t u w := by
  have h : (q ≫ t) ≫ Space.diagonal π = q ≫ pb.lift t u w :=
    pb.hom_ext rfl e
  exact ⟨ptMap (q ≫ t) x, by rw [← ptMap_comp,h,ptMap_comp]⟩


variable [Gates] (het : Etale π)
include het

lemma eq_of_mem {Z : Spc} (q : Z ⟶ W) (h : ∀ x, ptMap q x ∈ locus π t u w) :
    q ≫ t = q ≫ u := by
  obtain ⟨b,e⟩ := (Gates.diag het).exists_lift (q ≫ pb.lift t u w) (by
    rintro _ ⟨x,rfl⟩; rw [ptMap_comp]; exact h x)
  exact (show q ≫ t = b from congrArg (· ≫ pb.fst ..) e.symm).trans
    (congrArg (· ≫ pb.snd ..) e)

lemma mem_field {K : Type} [Field K] (q : spec K ⟶ W) (x) :
    ptMap q x ∈ locus π t u w ↔ q ≫ t = q ≫ u := by
  refine ⟨fun h => eq_of_mem π t u w het q (fun y => ?_),
    fun e => mem_of π t u w q e x⟩
  have : Subsingleton (spec K).Pt := (ptSpec _).injective.subsingleton
  exact Subsingleton.elim x y ▸ h

lemma clopen (hin : FiniteMap π) : IsClopen (locus π t u w) :=
  (show IsClopen (Set.range (ptMap (Space.diagonal π))) from
    ⟨hin.proper.separated.diagonal.universallyClosed.isClosed_range,
      (Gates.diag het).isOpen⟩).preimage
    (continuous_ptMap _)



include w in
lemma eq_dense {Z : Spc} (q : Z ⟶ W) (dense : DenseRange (ptMap q))
    (hin : FiniteMap π) (eq : q ≫ t = q ≫ u) : t = u := by
  refine eq_of_mem π t u w het (𝟙 _) (fun x => ?_)
  refine (clopen π t u w het hin).isClosed.closure_subset_iff.mpr ?_ (dense _)
  rintro _ ⟨y,rfl⟩
  exact mem_of _ _ _ _ q eq y

end Gate

/-! Extend a TorsorCover from a dense base change, extending the right maps. -/

lemma dense_smooth {π : Y ⟶ X} (het : Smooth π)
    {X' Y' : Spc} {π' : Y' ⟶ X'} {i : X' ⟶ X} {j : Y' ⟶ Y}
    (sq : IsPullback j π' π i) (h : DenseRange (ptMap i)) :
    DenseRange (ptMap j) := by
  change Dense (Set.range _)
  rw [sq.range_ptMap]
  exact h.preimage (het.flat.isOpenMap het.locallyFinitePresentation)

private lemma extend_existsUnique {Z : Type*} [TopologicalSpace Z] {ι : Type*} [Finite ι]
    (U : ι → Set Z) (c : ∀ a, IsClopen (U a)) {s : Set Z} (d : Dense s)
    (h : ∀ z ∈ s, ∃! a, z ∈ U a) (z) : ∃! a, z ∈ U a := by
  have v : z ∈ ⋃ a, U a :=
    (isClosed_iUnion_of_finite (fun a => (c a).isClosed)).closure_subset_iff.mpr
      (fun z hz => Set.mem_iUnion.mpr (h z hz).exists) (d z)

  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp v
  refine ⟨a,ha,fun b hb => ?_⟩
  obtain ⟨y,hy',hy⟩ := d.inter_open_nonempty (U a ∩ U b)
    ((c a).isOpen.inter (c b).isOpen) ⟨z,ha,hb⟩
  exact (h y hy).unique hy'.2 hy'.1

variable [Gates] {π : Y ⟶ X} {G : Type} [Group G] {X' : Spc}
  (S : TorsorCover G X') {i : X' ⟶ X} {j : S.Y ⟶ Y}
  (sq : IsPullback j S.π π i) (d : DenseRange (ptMap i))
  (het : Etale π) (hin : FiniteMap π)
  (r : G → (Y ⟶ Y)) (hr : ∀ g, r g ≫ π = π)
  (c : ∀ g, S.right g ≫ j = j ≫ r g)

include sq d hin in
private lemma ext_surj (x : X.Pt) : x ∈ Set.range (ptMap π) := by
  refine hin.universallyClosed.isClosed_range.closure_subset_iff.mpr ?_ (d x)
  rintro _ ⟨y,rfl⟩
  obtain ⟨K,q,b,rfl⟩ := Gates.probe y
  obtain ⟨u,rfl⟩ := S.fibers.lift q
  refine ⟨ptMap j (ptMap u b), ?_⟩
  rw [← ptMap_comp,sq.w,ptMap_comp,ptMap_comp]


omit [Gates] in
include sq c in
private lemma ext_geom (K : GeoFld) (y z : spec K ⟶ Y) (x : spec K ⟶ X')
    (hy : y ≫ π = x ≫ i) (hz : z ≫ π = x ≫ i) :
    ∃! g, y ≫ r g = z := by
  let u := sq.lift y x hy
  let v := sq.lift z x hz
  obtain ⟨g,h,w⟩ := S.fibers.transport u v ((sq.lift_snd ..).trans (sq.lift_snd ..).symm)
  change u ≫ S.right g = v at h
  refine ⟨g, ?_,fun a ha => w a (sq.hom_ext ?_ ?_)⟩
  · have h' := congrArg (· ≫ j) h
    rw [Category.assoc,c, ← Category.assoc, sq.lift_fst, sq.lift_fst] at h'
    exact h'
  · rw [Category.assoc,c, ← Category.assoc, sq.lift_fst, sq.lift_fst]
    exact ha
  · rw [Category.assoc,S.over,sq.lift_snd,sq.lift_snd]


variable [Finite G]
include sq d het hin hr c

lemma ext_fibers : FiberLaw π r where
  lift {K} _ _ x :=
    hin.integralMap.exists_lift_geom x ((ptSpec _).symm ⊥) (ext_surj S sq d hin _)
  transport {K} _ _ y z e := by
    let a := pb.fst π π
    let b := pb.snd π π
    have w (g) : (a ≫ r g) ≫ π = b ≫ π := by rw [Category.assoc,hr]; exact pb.condition ..
    let U g := Gate.locus π _ _ (w g)
    let p := pb.fst (a ≫ π) i
    let t := pb.snd (a ≫ π) i
    have hp : DenseRange (ptMap p) :=
      dense_smooth (((het.base (pb.isPullback π π).flip).comp het).smooth)
        (pb.isPullback ..) d
    let x := pb.lift y z e
    let s : (spec K).Pt := (ptSpec _).symm ⊥
    have h : ∃! g, ptMap x s ∈ U g := by
      refine extend_existsUnique U (fun _ => Gate.clopen π _ _ _ het hin) hp ?_ _
      rintro _ ⟨l,rfl⟩
      obtain ⟨K,q,m,rfl⟩ := Gates.probe l
      rw [← ptMap_comp]
      have h₁ : (q ≫ p ≫ a) ≫ π = (q ≫ t) ≫ i := by
        exact congrArg (q ≫ ·) (pb.condition (a ≫ π) i)
      have h₂ : (q ≫ p ≫ b) ≫ π = (q ≫ t) ≫ i := by
        rw [← h₁]
        exact congrArg ((q ≫ p) ≫ ·) (pb.condition π π).symm

      exact (existsUnique_congr (fun g => Gate.mem_field π _ _ (w g) het (q ≫ p) m)).mpr
        (ext_geom S sq r c K _ _ _ h₁ h₂)
    exact (existsUnique_congr (fun g => Gate.mem_field π _ _ (w g) het x s)).mp h

def extension : TorsorCover G X where
  Y := Y
  π := π
  etale := het
  finite := hin
  right := r
  over := hr
  fibers := ext_fibers S sq d het hin r hr c
  one := Gate.eq_dense π _ (𝟙 _) (hr _) het j (dense_smooth het.smooth sq d) hin (by
    rw [← c,S.one]; rfl)
  mul g h := by
    refine Gate.eq_dense π _ _ (by rw [hr,Category.assoc,hr,hr]) het j
      (dense_smooth het.smooth sq d) hin ?_
    rw [← c,S.mul,Category.assoc,c,← Category.assoc,c]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
