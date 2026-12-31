module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Ribbon.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.StepQuot

/-! # Identification of interval choices with Grassmannian points -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n r : ℕ} {d : Bool} {X Y : Space k}

variable {s t : ℕ} {f : X ⟶ Y} {H L : Y ⟶ lat p k n} {M : X ⟶ lat p k n}
  (h : Ribbon true r H L) (u : Ribbon true s (f ≫ H) M) (l : Ribbon true t M (f ≫ L))
  [PerfectLocal p X] [PerfectLocal p Y]
  {A : CommAlgCat.{0} k} [PerfectRing A p]

namespace Chart

open GhostSystem.Lat

def q :
    (h.base f).sheet.obj ⟶ u.sheet.obj :=
  (cmp (h.base f).down.le u.down.le le_rfl l.down.le).hom

def i :
    l.sheet.obj ⟶ (h.base f).sheet.obj :=
  (cmp l.down.le (h.base f).down.le u.down.le le_rfl).hom

omit [PerfectLocal p Y] in
lemma seq : QC.PShortSeq (i h u l) (q h u l) :=
  pshort u.down l.down (h.base f).down

def map : X ⟶ Grass h.sheet.obj s :=
  Grass.lift f _ u.rank _ (surj_short (h.baseDownIso f) (seq h u l))

lemma over : map h u l ≫ Grass.π .. = f := rfl

lemma top : Nonempty (u.sheet.obj ≅ (QC.pull (map h u l)).obj (Grass.Q ..)) :=
  ⟨(Grass.liftIso ..).symm⟩

lemma bottom : Nonempty (l.sheet.obj ≅ (QC.pull (map h u l)).obj (Grass.K ..)) :=
  short_kernel (seq h u l) _ _

private def Fits (a : Grass h.sheet.obj s A) (N : Lat p n A) : Prop :=
  ∀ v : (atL H a.base).sub, h.write a.base v ∈ a.pt.kernel ↔ v.val ∈ N.sub

private lemma map_fits (a : X A) : Fits h ((map h u l).app a) (atL M a) := by
  intro v
  change (q h u l).app a ((h.baseDownIso f).inv.app a (h.write (f.app a) v)) = 0 ↔ _
  have step : (q h u l).app a ((h.base f).write a v) = u.write a v :=
    cmp_proj (h.base f).down.le u.down.le le_rfl l.down.le a v
  erw [← h.base_write, QC.inv_hom_app, step, u.write_zero]

private lemma exists_fits (a : Grass h.sheet.obj s A) :
    ∃ N, Span true s (atL H a.base) N ∧ Below true (atL L a.base) N ∧ Fits h a N := by
  let U := atL H a.base
  let g := a.pt.kernel.mkQ.comp (h.write a.base)
  let K := g.ker.map U.sub.subtype
  have lo : K ≤ U.sub := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have test (v : U.sub) : g v = 0 ↔ v.val ∈ K := by
    constructor
    · exact fun hv => ⟨v, hv, rfl⟩
    · rintro ⟨x, hx, e⟩
      obtain rfl : x = v := Subtype.ext e
      exact hx
  have step := IsModification.of_surjective (leg_p ..) lo g
    ((Submodule.mkQ_surjective _).comp (h.write_surj _)) test a.pt.2
  refine ⟨U.after step, step, ?_, ?_⟩
  · intro x hx
    have xU : x ∈ U.sub := (h.down a.base).le hx
    have hz : h.write a.base ⟨x, xU⟩ = 0 := (h.write_zero ..).mpr hx
    refine (test ⟨x, xU⟩).mp ?_
    rw [LinearMap.comp_apply, hz, map_zero]
  · intro v
    exact ((Submodule.Quotient.mk_eq_zero _).symm).trans (test v)

private lemma fits_unique {a b : Grass h.sheet.obj s A} (e : a.base = b.base)
    {N : Lat p n A} (ha : Fits h a N) (hb : Fits h b N) : a = b := by
  rcases a with ⟨a, w⟩
  rcases b with ⟨b, v⟩
  change a = b at e
  subst b
  congr
  apply QuotientPoint.ext
  ext z
  obtain ⟨x, rfl⟩ := h.write_surj _ z
  exact (ha x).trans (hb x).symm

private lemma map_le {a b : X A} (e : (map h u l).app a = (map h u l).app b) :
    atL M a ≤ atL M b := by
  have fb : Fits h ((map h u l).app a) (atL M b) := e ▸ map_fits _ _ _ b
  intro x hx
  exact (fb ⟨x, (u.down a).le hx⟩).mp ((map_fits ..).mpr hx)

lemma perfect
    (ext : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] {a b : X A},
      f.app a = f.app b → atL M a = atL M b → a = b)
    (all_choices : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (a : Y A) (N : Lat p n A),
      Span true s (atL H a) N → Below true (atL L a) N →
      ∃ b, f.app b = a ∧ atL M b = N) :
    PerfectEquiv p (map h u l) := by
  intro A _
  constructor
  · intro a b e
    exact ext (congrArg Grass.Point.base e)
      (le_antisymm (map_le _ _ _ e) (map_le _ _ _ e.symm))
  · intro z
    obtain ⟨N, m, c, hz⟩ := exists_fits h z
    obtain ⟨b, e, rfl⟩ := all_choices _ _ m c
    exact ⟨b, fits_unique h e (map_fits _ _ _ b) hz⟩

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
