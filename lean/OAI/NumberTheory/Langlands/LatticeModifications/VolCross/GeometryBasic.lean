module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Inc.Divisor

import OAI.NumberTheory.Langlands.GrassChart
import OAI.NumberTheory.Langlands.BShortKernel

/-!
# Elementary incidence geometry and blowup property

Treat the construction for an arbitrary map to a line. Incidence
is universal for a choice of quotient line through which the map
factors. Thus it has a unique lift off the zero locus; it also has
a unique lift after principalization, by taking the image as quotient.
-/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

namespace Inc

variable {M : QC U}

section

variable (X : Line U) (a : M ⟶ X.sheaf)

lemma closed_locus : ClosedImm (locus a).ι := by
  obtain ⟨K, i, hi⟩ := (Grass.surjective_q M 1).exists_appSEPair
    (Grass.hasRank_Q M 1).isBundle
  let π := Grass.π M 1
  apply closed_of_zero (X.pull π) (i ≫ (QC.pull π).map a) (by infer_instance)
  intro A x
  suffices e :
      (locus a).mem x ↔ ∀ v, a.app x.base (i.app x v) = 0 from
    ⟨by rintro ⟨y, rfl⟩; exact e.mp y.2,
     fun h => ⟨⟨x, e.mpr h⟩, rfl⟩⟩
  change x.pt.kernel ≤ _ ↔ _
  rw [← Grass.ker_q]
  constructor
  · exact fun h v => h ((hi.exact x _).mpr ⟨v, rfl⟩)
  · intro h v hv
    obtain ⟨w, rfl⟩ := (hi.exact x v).mp hv
    exact h w

lemma lift_surj (x : U A) (hs : Function.Surjective (a.app x)) :
    ∃! y, (proj a).app y = x := by
  let p : QuotientPoint A (M.obj x) 1 :=
    ⟨(a.appL x).ker, (X.isLine x).equiv ((a.appL x).quotKerEquivOfSurjective hs).symm⟩
  refine ⟨⟨⟨x, p⟩, le_refl p.kernel⟩, rfl, ?_⟩
  rintro ⟨⟨y, t⟩, h⟩ e
  change y = x at e
  subst y
  exact Subtype.ext (congrArg (Grass.Point.mk x) (QuotientPoint.eq_of_le h))

/-- Center represented by z. -/
structure Center (z : T ⟶ U) : Prop where
  mono : Mono z
  range ⦃A : CommAlgCat.{0} k⦄ (x : U A) : x ∈ Set.range z.app ↔ (zeros a).mem x

end

namespace Center

open Langlands

variable {X : Line U} {a : M ⟶ X.sheaf} {z : T ⟶ U}
  (C : Center X a z)
include C

lemma closed : ClosedImm z :=
  closed_of_zero X a C.mono C.range

lemma off : IsoOver (proj a) (outside z) :=
  fun x hx => lift_surj X a x
    (surj_outside X a (fun _ y => (C.range y).mpr) x hx)

lemma mem (x : T A) : (zeros a).mem (z.app x) :=
  (C.range _).mp ⟨x, rfl⟩

abbrev exc := Inc.exc a z C.mem

lemma pb : IsPullback C.exc (Grass.π _ _) (proj a) z := by
  have s := Grass.isPullback z M 1
  refine isPullback_of_app rfl
    (fun _ _ _ h1 h2 => by
      have h := congrArg Subtype.val h1
      exact s.app_ext h h2) ?_
  intro A x t e
  obtain ⟨y, h1, h2⟩ := s.exists_app x.1 t e
  exact ⟨y, Subtype.ext h1, h2⟩

lemma closed_exc : ClosedImm C.exc :=
  C.closed.base C.pb.flip

lemma exc_iff (x : (locus a).space A) :
    x ∈ Set.range C.exc.app ↔ (zeros (h a)).mem x := by
  change _ ↔ ∀ v, (h a).app x v = 0
  rw [h_zero, ← C.range]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y.base, rfl⟩
  · rintro ⟨t, e⟩
    obtain ⟨y, hy, -⟩ := C.pb.exists_app x t e.symm
    exact ⟨y, hy⟩

end Center

section

variable {N : QC U} (a : M ⟶ N)

/-- After principalizing, unique lift. -/
lemma terminal (f : T ⟶ U)
    (pr : InvertibleImage ((QC.pull f).map a)) :
    ∃! g, g ≫ proj a = f := by
  obtain ⟨L, p, j, hp, hj, e⟩ := pr
  have ok : ∀ {A} (x : T A), (locus a).mem ((Grass.lift f M L.isLine p hp).app x) := by
    intro A x v hv
    change p.app x v = 0 at hv
    change ((QC.pull f).map a).app x v = 0
    erw [← e, QC.comp_app, hv, QC.Hom.app_zero]
  refine ⟨(locus a).lift _ ok, rfl, ?_⟩
  rintro g rfl
  let q' : (QC.pull (g ≫ proj a)).obj M ⟶ ((D a).pull g).sheaf :=
    (QC.pull g).map (q a)
  have hq : Surjective q' := (surjective_q a).pull g
  let j' : ((D a).pull g).sheaf ⟶ (QC.pull (g ≫ proj a)).obj N :=
    (QC.pull g).map (h a)
  have factor : q' ≫ j' = (QC.pull (g ≫ proj a)).map a :=
    QC.hom_ext fun _ x => h_q a (g.app x)

  -- p kills ker q', by monicity of j.
  obtain ⟨K, i, hi⟩ := hq.exists_appSEPair ((D a).pull g).isLine.isBundle
  have hi0 : i ≫ p = 0 := by
    rw [← cancel_mono j, Category.assoc, e, ← factor, ← Category.assoc, hi.zero,
      Limits.zero_comp, Limits.zero_comp]

  refine Space.hom_ext fun A x => Subtype.ext ?_
  refine congrArg (Grass.Point.mk (g.app x).1.base) (QuotientPoint.eq_of_le ?_)
  change (g.app x).1.pt.kernel ≤ (p.appL x).ker
  rw [← Grass.ker_q]
  intro v hv
  obtain ⟨w, rfl⟩ := (hi.exact x v).mp hv
  exact congrArg (·.app x w) hi0

end
end Inc

namespace Frame

variable (F : Frame m U)

lemma center : Inc.Center F.x.X F.alpha F.z where
  mono := inferInstanceAs (Mono (Inc.zeros F.alpha).ι)
  range _ x := ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

lemma Extension.center {F : Frame m U} (R : F.Extension) :
    Inc.Center F.x.X R.alpha F.z where
  mono := F.center.mono
  range _ x := (F.center.range x).trans (Inc.zeros_comp F.alpha R.surjective x).symm

/-- Quotients agree on the zero locus. -/
lemma sameZ : Pic.pull F.z F.x.X.cls = Pic.pull F.z F.y.X.cls := by
  rw [Pic.pull_cls, Pic.pull_cls]
  apply Line.cls_eq
  refine (F.x.surjective.pull F.z).compare (F.y.surjective.pull F.z) ?_
  intro A z
  let x := F.z.app z
  let pt (b : Axis m F.Q) : QuotientPoint A (F.Q.obj x) 1 :=
    ⟨(b.p.appL x).ker,
      (b.X.isLine x).equiv ((b.p.appL x).quotKerEquivOfSurjective (b.surjective x)).symm⟩
  have e : pt F.y = pt F.x := by
    refine QuotientPoint.eq_of_le fun v hv => ?_
    obtain ⟨w, rfl⟩ := (F.y.short.appSEPair.exact x v).mp hv
    exact z.2 w
  exact congrArg QuotientPoint.kernel e.symm

@[expose] def RegularGraph : Prop :=
  Inc.RegularMap F.D (F.x.X.pull F.π) (Inc.h F.alpha)

variable {F}

lemma RegularGraph.blowup (h : F.RegularGraph) : F.Blowup where
  invertible :=
    ⟨F.D, Inc.q F.alpha, Inc.h F.alpha, Inc.surjective_q F.alpha,
     Inc.RegularMap.mono h, QC.hom_ext fun _ => Inc.h_q F.alpha⟩
  terminal := Inc.terminal F.alpha

lemma RegularGraph.cut (h : F.RegularGraph) :
    Cut F.exc (-F.D.cls + Pic.pull F.π F.x.X.cls) :=
  Inc.RegularMap.cut h (ClosedImm.defines F.center.closed_exc).mono (fun _ => F.center.exc_iff)

end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
