module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.Descends
public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.TraitPoint.Admissible.Overlap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# The thin patch cover criterion
-/
@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace ThinPatch

lemma locus_over (t : Param X) (g : Y ⟶ X) :
    locus (t.over g) = ptMap g ⁻¹' locus t := by
  rw [locus,locus,preimage_compl, ← QC.Sec.zeroSet_pull]; rfl

lemma isoUnit_iff (t : Param X) (g : Y ⟶ X) :
    IsoUnit t g ↔ IsoAbove g (locus t) :=
  ⟨fun h _ x hx => h x ((in_locus t x).mp hx),
    fun h _ x hx => h x ((in_locus t x).mpr hx)⟩

variable {t : Param X} {f : U ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
lemma Both.of_reduced (a : Affine f) (b : Flat f)
    (lift : ∀ {K : CommAlgCat k} [IsReduced K] (x : X K), t.val x = 0 → ∃ y, f.app y = x) :
    Both t f := by
  intro A x
  obtain ⟨B,φ,i,hi⟩ := a.exists_sq (ofPoint x)
  have h₀ : ∀ p : PrimeSpectrum A, t.val x ∈ p.asIdeal → ∃ q, primeMap φ q = p := by
    intro p hp
    have e : t.val (X.map (toResidue p) x) = 0 := by
      rw [← t.map]
      change t.val x ∈ (primeMap (toResidue p) ⊥).asIdeal
      rwa [primeMap_toResidue]
    obtain ⟨y,hy⟩ := lift _ e
    obtain ⟨g,-,hg⟩ := hi.exists_app y (toResidue p) hy
    change φ ≫ g = toResidue p at hg
    exact ⟨primeMap g ⊥, by rw [← primeMap_comp, hg, primeMap_toResidue]⟩
  let C : Bool → CommAlgCat k
    | true => B
    | false => AwayAlg (t.val x)
  let d : ∀ j, A ⟶ C j
    | true => φ
    | false => toAway (t.val x)
  refine ⟨⟨Bool,C,d,?_,?_⟩, ?_⟩
  · rintro (_|_)
    · exact flat_toAway _
    · exact (b.base hi).spec
  · intro p
    by_cases hp : t.val x ∈ p.asIdeal
    · exact ⟨true,h₀ p hp⟩
    · exact ⟨false,exists_primeMap_toAway hp⟩
  · rintro (_|_) D g
    · have hu : IsUnit (t.val (X.map (d false ≫ g) x)) := by
        rw [← t.map]
        exact isUnit_comp_toAway _ g
      exact ⟨false,leftPoint t f _ hu,rfl⟩
    · exact ⟨true,i.app g,hi.w_app g⟩

end ThinPatch
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory Langlands.AG Space Shape ThinPatch

variable {R : Roster} {S : Shape R} {O : Layer S} {b : TraitPoint S}

def dial (R : Roster) : Param R.line where
  val x := core.proj R.p _ x
  map φ x := congrArg (fun g => g.hom x) (core.map_proj R.p φ).symm
  inv := by rintro A x y a ⟨rfl, rfl⟩; rfl

lemma generic_dial (R : Roster) : R.generic = locus (dial R) :=
  R.generic_eq

set_option backward.isDefEq.respectTransparency.types false in
lemma dial_zero {K : R.Alg} [IsReduced K] {x : R.line K} (e : (dial R).val x = 0) :
    x = (0 : R.Coord K) := by
  have := R.isAffine_line.qcSepScheme
  have c : ClosedImm R.origin :=
    .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated
  have r : Set.range (ptMap (ofPoint x)) ⊆ Set.range (ptMap R.origin) := by
    rw [range_ptMap_ofPoint, R.range_origin]
    rintro _ ⟨p,rfl⟩
    exact R.coordinate.mem_zeroSet e _
  have k : Reduced (Spec K) := by
    intro A y
    exact (mem_red _).mpr <| FLocal.of_forall (fun f =>
      ⟨K,inferInstance,𝟙 K,fun _ => trivial,y ≫ f,by simp⟩)
  obtain ⟨h,eq⟩ := c.exists_lift k _ r
  refine (R.line.map_id x).symm.trans ?_
  rw [← ofPoint_app, ← eq]; rfl

lemma TraitPoint.Admissible.setup (hb : b.Admissible) [IsPerfect R.p R.line] :
    Setup R.p (dial R) (ofPoint b.t) := by
  have a := (IsAffine.spec _).affine R.isAffine_line (ofPoint b.t)
  refine ⟨Both.of_reduced a hb.flat ?_,?_,a,hb.flat,?_⟩
  · intro K _ x e
    rw [dial_zero e]
    exact hb.origin _
  · intro A B φ u v e h
    change b.B ⟶ A at u v
    change u ≫ φ = v ≫ φ
    ext x
    apply sub_eq_zero.mp
    change φ.hom (u.hom x) - φ.hom (v.hom x) = 0
    rw [← map_sub]
    apply h
    erw [ofPoint_app, ← Parameter.map]
    exact hb.overlap e x
  · intro Y Z _ _ _ sq y
    have := hb.perfect
    exact sq.isPerfect _

/-- Alleged algebraization on spaces (forgetting motion). -/
structure Landing (Y : Relative O b.backdrop) where
  space : Space R.k
  map : space ⟶ O.space
  leg : Y.space ⟶ space
  cart : IsPullback leg Y.map map (pb.fst ..)

namespace Landing

variable {Y : Relative O b.backdrop} (Z : Landing Y)

def param : Param Z.space := (dial R).over (Z.map ≫ O.t)

lemma sq : IsPullback Y.base Z.leg b.backdrop.param (Z.map ≫ O.t) :=
  Z.cart.flip.paste_horiz (pb.isPullback ..).flip

lemma at_leg {A} (y : Y.space A) :
    Z.param.val (Z.leg.app y) = Y.param.val y :=
  congrArg (fun t => core.proj R.p _ t) (Z.sq.w_app y).symm

lemma setup [IsPerfect R.p R.line] (hb : b.Admissible) :
    Setup R.p Z.param Z.leg := hb.setup.base Z.sq

lemma locus_eq :
    locus Z.param = ptMap Z.map ⁻¹' O.generic := by
  rw [param,locus_over,Layer.generic,generic_dial]
  ext p
  simp only [Set.mem_preimage,ptMap_comp]

lemma preimage_locus :
    ptMap Z.leg ⁻¹' locus Z.param = ptMap Y.over ⁻¹' O.generic := by
  rw [Z.locus_eq,Relative.over, ← Z.cart.w]
  ext p
  simp only [Set.mem_preimage,ptMap_comp]

lemma special_lift (hb : b.Admissible) {A} (x : Z.space A)
    (h : (Z.map ≫ O.t).app x = (0 : R.Coord A)) : ∃! y, Z.leg.app y = x := by
  obtain ⟨a,ha⟩ := hb.origin A
  obtain ⟨y,hy,e⟩ := Z.sq.exists_app a x (ha.trans h.symm)
  refine ⟨y,e,fun z ez => Z.sq.app_ext ?_ (ez.trans e.symm)⟩
  rw [hy]
  exact hb.unique_origin ((Z.sq.w_app z).trans (by rw [ez,h])) ha

lemma dense [IsPerfect R.p R.line] (hb : b.Admissible) (h : Y.Projective) :
    Dense (ptMap Z.map ⁻¹' O.generic) := by
  rw [← Z.locus_eq]
  intro p
  obtain ⟨(_|_),q,rfl⟩ := FpqcJoint.pt (Z.setup hb).both p
  · exact subset_closure ((range_ptMap_onSet _).le ⟨q,rfl⟩)
  · have mem : q ∈ closure (ptMap Z.leg ⁻¹' locus Z.param) := by
      rw [Z.preimage_locus]; exact h.dense q
    exact closure_minimal (Set.preimage_mono subset_closure)
      (isClosed_closure.preimage (continuous_ptMap _)) mem

def trap : pb Y.over O.spIncl ⟶ Z.space := pb.fst .. ≫ Z.leg

lemma catcher (hb : b.Admissible)
    (hi : IsoUnit ((dial R).over O.t) Z.map)
    {A : R.Alg} (ha : IsField A) (x y : Z.space A) (e : Z.map.app x = Z.map.app y)
    (h : x ≠ y) : ∃ a, Z.trap.app a = x := by
  let := ha.toField
  have v : (Z.map ≫ O.t).app x = (0 : R.Coord A) := by
    apply dial_zero
    by_contra hn
    exact h ((hi (Z.map.app x) (isUnit_iff_ne_zero.mpr hn)).unique rfl e.symm)
  obtain ⟨z,hz⟩ := (Z.special_lift hb x v).exists
  refine ⟨⟨(z,⟨_,v⟩),?_⟩,hz⟩
  exact (Z.cart.w_app z).symm.trans (by rw [hz]; rfl)

end Landing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
