module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Line
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Geo.Limit.SnPairSpec
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-!
# Good pairs

Packed/unpacked equivalence. And availability after shrinking.
The tower for line spread, also useful for cells.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory AlgebraicGeometry Spread Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable {K : Type} [Field K] {d : ℕ}

lemma good_iff (U : SchFT A) : HasGoodPair U ↔ ∃ X : SNC A, X.U = U := by
  constructor
  · rintro ⟨Y, j, n, B, proj, snc, op, hr⟩
    exact ⟨{ bar := Y, Label := Fin n, D := B, snc := snc, U := U, j := j,
             range := hr }, rfl⟩
  · rintro ⟨X, rfl⟩
    let := Fintype.ofFinite X.Label
    let e := (Fintype.equivFin X.Label).symm
    refine ⟨X.bar, X.j, _, (X.D ∘ e), X.projective, X.snc.restrict e.injective, X.openImm, ?_⟩
    intro x
    rw [X.range, ← e.forall_congr_right]
    rfl

lemma good_iso {U V : SchFT A} (h : HasGoodPair U) (e : V ≅ U) : HasGoodPair V := by
  obtain ⟨Y, j, n, B, proj, snc, op, hr⟩ := h
  refine ⟨Y, e.hom ≫ j, n, B, proj, snc, ?_, ?_⟩
  · rw [SFT.comp_hom]; infer_instance
  · intro x
    change x ∈ Set.range (j.hom ∘ e.hom.hom) ↔ _
    rw [e.hom.hom.surjective.range_comp, hr]

lemma good_change {f : A →+* B} {U : SchFT A} {V : SchFT B}
    (c : SFT.Cart (Sp.map f) V U) (h : HasGoodPair U) :
    HasGoodPair V := by
  obtain ⟨X, rfl⟩ := (good_iff _).mp h
  exact good_iso ((good_iff _).mpr ⟨X.baseChange (Sp.map f), rfl⟩) (c.iso (X.U.cart _))

lemma good_affine [CharZero K] [Resolution] (X : SchFT K)
    (ha : IsAffine X.X) (hs : Smooth X.π) : HasGoodPair X := by
  obtain ⟨Y, h, _⟩ := SnPair.compactify_affine X
  exact (good_iff X).mpr ⟨Y, h⟩

namespace LineSpread

open scoped nonZeroDivisors

abbrev Stage (K : Type) [Field K] := RingTower.Denom (K[X])⁰

abbrev ring (K : Type) [Field K] := RingTower.localize (K[X])⁰ (RatFunc K)

abbrev tower (K : Type) [Field K] := (ring K).spec

abbrev index (D : K[X]) (h : D ≠ 0) : Stage K := ⟨D, mem_nonZeroDivisors_of_ne_zero h⟩

lemma nz (i : Stage K) : i.val ≠ 0 :=
  nonZeroDivisors.ne_zero i.property

def into {i j : Stage K} (h : i ≤ j) : Loc i.val →+* Loc j.val :=
  ((ring K).map (WithTop.coe_le_coe.mpr h)).hom

lemma sub {i j : Stage K} (h : i ≤ j) : LocSub (into h) := by
  rw [LocSub, Over.iff_poly, mapRingHom_id, RingHom.comp_id]
  have hu : IsUnit (Loc.pol j.val i.val) :=
    isUnit_of_dvd_unit (map_dvd (Loc.pol j.val) (show i.val ∣ j.val from h)) (Loc.unit _)
  have e : into h = IsLocalization.Away.lift i.val hu := rfl
  rw [e]
  exact RingHom.ext (IsLocalization.Away.lift_eq (S := Loc i.val) i.val hu)

def gen (i : Stage K) : Loc i.val →+* RatFunc K :=
  ((ring K).map (show (↑i : WithTop (Stage K)) ≤ ⊤ from le_top)).hom

lemma gen_pol (i : Stage K) (x) : gen i (Loc.pol i.val x) = algebraMap K[X] _ x :=
  IsLocalization.Away.lift_eq _ (IsLocalization.map_units (RatFunc K) (⟨_, i.property⟩ : (K[X])⁰)) x

lemma gen_into {i j : Stage K} (h : i ≤ j) :
    (gen j).comp (into h) = gen i :=
  RingHom.ext fun x => (ring K).map_map (WithTop.coe_le_coe.mpr h) le_top x

lemma gen_c (i : Stage K) (a : K) : gen i (Loc.c i.val a) = algebraMap K _ a := by
  rw [← Loc.pol_C, gen_pol]
  rfl

lemma gen_coord (i : Stage K) : gen i (coord i.val) = RatFunc.X :=
  (gen_pol ..).trans RatFunc.algebraMap_X

lemma gen_flat (i : Stage K) : (gen i).Flat := by
  apply Loc.flat_of_injective (nz i)
  rw [show (gen i).comp _ = _ from RingHom.ext (gen_pol i)]
  exact IsFractionRing.injective ..

lemma fixed (i : Stage K) :
    FixedBase (tower K) (fun j : Scope i => (tower K).map j.le) :=
  fun _ _ h => (tower K).map_comp _ (Scope.mono_idx h)

end LineSpread

namespace Family

open LineSpread

private lemma towerSpread [SnPairSpread]
    {I : Type} [Preorder I] [IsDirectedOrder I]
    (R : RingTower (WithTop I)) [R.Good] (i : I)
    (U : SFT (R.spec.obj (↑i))) (fp : IsFP U.π)
    (good : HasGoodPair (U.baseChange (R.spec.map le_top))) :
    ∃ j, ∃ hij : i ≤ j, HasGoodPair (U.baseChange (R.spec.map (WithTop.coe_le_coe.mpr hij))) := by
  have : Nonempty I := ⟨i⟩
  have hf : FixedBase R.spec (fun k : Scope i => R.spec.map k.le) :=
    fun _ _ h => R.spec.map_comp _ (Scope.mono_idx h)
  obtain ⟨k, hk, h⟩ := eventually_stages.mp
    (SnPairSpread.eventual (hf.baseChange U fp) ((good_iff _).mp good))
  obtain ⟨j, hij, rfl⟩ := Scope.exists_of hk
  exact ⟨j, hij, (good_iff _).mpr (h _ le_rfl)⟩

lemma spread_good [SnPairSpread] (i : LineSpread.Stage K)
    (U : SchFT (Loc i.val)) (fp : IsFP U.π)
    (good : HasGoodPair (U.baseChange (Sp.map (gen i)))) :
    ∃ j, ∃ h : i ≤ j, HasGoodPair (U.baseChange (Sp.map (into h))) :=
  towerSpread (LineSpread.ring K) i U fp good

private lemma restrict_good (F : Family K d) {D : K[X]} (hd : D ≠ 0)
    (r : F.R →+* Loc D) (hr : LocSub r)
    (g : HasGoodPair (F.space.baseChange (Sp.map r))) :
    ∃ G : Family K d, G.Restricts F ∧ G.Good :=
  ⟨F.changeBase r hd, restricts (F.pullback r hd) hr, g⟩

lemma shrink [CharZero K] [SnPairSpread] [Resolution] (F : Family K d) :
    ∃ G : Family K d, G.Restricts F ∧ G.Good := by
  let i := LineSpread.index F.D F.nonzero
  have fp : IsFP F.space.π := have := F.smooth; IsFP.mk
  let c := F.space.cart (Sp.map (gen i))
  have h := good_affine _ (F.cart_geo c).1 (MorphismProperty.of_isPullback c.pb F.smooth)
  obtain ⟨j, hj, g⟩ := spread_good i F.space fp h
  exact F.restrict_good (nz j) (into (i := i) hj) (LineSpread.sub (i := i) hj) g

lemma constant_geometry (F : Family K d) {Y : SchFT K}
    (c : SFT.Cart (Sp.map (Loc.c F.D)) F.space Y) {t} (ht : F.Here t) :
    IsAffine Y.X ∧ SmoothOfRelativeDimension d Y.π := by
  obtain ⟨s, hs, -⟩ := Loc.value ht
  obtain ⟨c', -⟩ := cartLift c ((SFT.Cart.id Y).cast Sp.map_id.symm) hs
  exact F.cart_geo c'

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma constant_family (Y : SchFT K) (ha : IsAffine Y.X) (hs : SmoothOfRelativeDimension d Y.π) :
    ∃ F : Family K d, F.Here 1 ∧ Nonempty (SFT.Cart (Sp.map (Loc.c F.D)) F.space Y) := by
  let D : K[X] := 1
  let X := Y.baseChange (Sp.map (Loc.c D))
  let c := Y.cart (Sp.map (Loc.c D))
  have : IsAffineHom X.π := MorphismProperty.of_isPullback c.pb (isAffineHom_of_isAffine _)
  have hd : D.eval 1 ≠ 0 := by simp [D]
  exact ⟨⟨D, one_ne_zero, X, isAffine_of_isAffineHom X.π,
    MorphismProperty.of_isPullback c.pb hs⟩, hd, ⟨c⟩⟩

end Family

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
