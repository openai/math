module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Chart
public import OAI.NumberTheory.Langlands.GrassDuality

/-! # Projective-bundle criterion -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n r : ℕ} {d : Bool} {X Y : Space k}

section
variable {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
  {U V W : Lat p n A} {s : ℕ}

/-- Width of the subinterval. -/
lemma Span.tail (h : Span d r U V) (m : Span d s U W) (c : Below d V W) :
    Span d (r-s) W V := by
  refine mk c ((m.lo.scale _).trans h.hi) ?_
  intro _ _ _ _ φ
  have := (c.map φ).level_le
  have := (h.map φ).diff
  have := (m.map φ).diff
  omega

omit [ZeroCast A p] [PerfectRing A p] in
lemma Span.unique [Nontrivial A] (h : Span d r U V) (m : Span d s U V) : r = s := by
  cases d <;> exact HasRank.unique (IsModification.hasRank h) (IsModification.hasRank m)

lemma Span.of_trivial [Subsingleton A] : Span d r U U := by
  refine of_fields (Commens.refl _) ?_
  intro _ _ _ _ φ
  have e := congrArg φ (Subsingleton.elim (0:A) 1)
  rw [map_zero, map_one] at e
  exact (zero_ne_one e).elim

omit [ZeroCast A p] [PerfectRing A p] in
lemma Below.antisymm (h : Below d U V) (g : Below d V U) : U = V := by
  cases d
  · exact le_antisymm g h
  · exact le_antisymm h g

end

namespace Param

variable {f : X ⟶ Y} {H L : Y ⟶ lat p k n} {M : X ⟶ lat p k n}

lemma base (w : Param d r f H L M) : Ribbon d r H L := fun _ _ => w.span

lemma mid (w : Param d r f H L M) : Ribbon d 1 (f ≫ H) M := fun _ _ => w.step

lemma tail (w : Param d r f H L M) : Ribbon d (r-1) M (f ≫ L) :=
  fun _ _ a => (w.span _).tail (w.step a) (w.low a)

variable [PerfectLocal p X] [PerfectLocal p Y]

lemma projective (w : Param d r f H L M) :
    ∃ g : X ⟶ Grass w.base.sheet.obj 1, g ≫ Grass.π .. = f ∧ PerfectEquiv p g ∧
      Nonempty (w.mid.sheet.obj ≅ (QC.pull g).obj (Grass.Q ..)) := by
  cases r with
  | zero =>
    -- Empty projective space. Directly check that the only perfect
    -- tests with points are trivial rings.
    have tight {A : CommAlgCat.{0} k} [PerfectRing A p] (a : X A) :
        atL M a = atL H (f.app a) :=
      (w.step a).lo.antisymm (by rw [span_zero.mp (w.span _)]; exact w.low a)
    have sur : QC.Surjective (0 : (QC.pull f).obj w.base.sheet.obj ⟶ w.mid.sheet.obj) := by
      refine QC.Surjective.of_perfect p ?_
      intro A _ a b
      cases subsingleton_or_nontrivial A
      · have : Subsingleton (w.mid.sheet.obj.obj a) := Module.subsingleton A _
        exact ⟨0, Subsingleton.elim ..⟩
      · have z := w.step a
        rw [tight] at z
        exact (one_ne_zero (z.unique (span_zero.mpr rfl))).elim
    refine ⟨Grass.lift _ _ w.mid.rank _ sur, rfl, ?_, ⟨(Grass.liftIso ..).symm⟩⟩
    intro A _
    constructor
    · intro a b e
      have eq : f.app a = f.app b := congrArg Grass.Point.base e
      exact w.ext eq (by rw [tight, tight, eq])
    · rintro ⟨z, q⟩
      have := (w.base.rank z).subsingleton
      have : Subsingleton A := by
        by_contra nt
        have := not_subsingleton_iff_nontrivial.mp nt
        have sub : q.kernel = ⊥ := Subsingleton.elim ..
        have h := q.2
        rw [sub] at h
        exact one_ne_zero ((h.equiv (Submodule.quotEquivOfEqBot _ rfl)).unique (w.base.rank z))
      obtain ⟨a, rfl, _⟩ := w.exists_pt z _ .of_trivial (w.span z).lo
      exact ⟨a, congrArg (Grass.Point.mk _) (QuotientPoint.ext (Subsingleton.elim ..))⟩
  | succ r =>
    cases d
    · -- For the up direction use the Grassmannian of complementary
      -- quotients then the duality isomorphism.
      let g := Chart.map w.base.rev w.tail.rev w.mid.rev
      have pe : PerfectEquiv p g := by
        refine Chart.perfect _ _ _ w.ext ?_
        intro _ _ a N m c
        have sub := (w.base.rev a).tail m c
        have : r.succ - (r.succ - 1) = 1 := by omega
        rw [this] at sub
        exact w.exists_pt _ _ sub m.lo
      let e := Grass.duality _ (r := r) (s := 1) w.base.rev.rank
      refine ⟨g ≫ e.hom, ?_, pe.comp (.of_isIso p e.hom), ?_⟩
      · erw [Category.assoc]
        exact (congrArg (g ≫ ·) (Grass.duality_hom_π _ (r := r) (s := 1) w.base.rev.rank)).trans
          (Chart.over ..)
      · obtain ⟨j⟩ := Chart.bottom w.base.rev w.tail.rev w.mid.rev
        refine ⟨QC.dualIso w.mid.rev.sheet
          ((Bund.pull g).obj (Grass.kernelBundle w.base.rev.sheet r)) j ≪≫ ?_⟩
        exact (QC.pull g).mapIso (Grass.dualityQuotient _ w.base.rev.rank).symm
    · exact ⟨Chart.map w.base w.mid w.tail, Chart.over ..,
        Chart.perfect _ _ _ w.ext w.exists_pt, Chart.top ..⟩

end Param
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
