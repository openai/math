module

import OAI.NumberTheory.Langlands.DG.Thick
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
public import OAI.NumberTheory.Langlands.DG.Eff

import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.DG.Full
import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
Readings on full packet domains. The target need not be abelian.
-/

namespace Test

variable {ι : Type} (S : Test ι)
  (D : Type*) [Category.{0} D] [Preadditive D] [Linear ℚ D]

/-- Evaluation in an additive target on a domain of packets. -/
structure Reading where
  dom : S.Packet → Prop
  eval : FullDom dom ⥤ D
  [add : eval.Additive]

attribute [instance] Reading.add

namespace Reading

open cpx

variable {S D} (R : S.Reading D)

/-- Evaluate a covered complex. -/
@[instance_reducible]
def apply (X : S.Tw.Obj) (h : Cover X R.dom) : (cpx D).Obj :=
  (map R.eval).obj (scope _ X h)

/-- Covered and effaceable at layer k (= degree -k). -/
def reads (X : S.Tw.Obj) (k : ℤ) : Prop :=
  ∃ h, Eff (R.apply X h) k

/-- The reading sends all covered null complexes to acyclics. -/
def Valid : Prop :=
  ∀ X, S.null X → ∀ h, Acyclic (R.apply X h)

/-- The same on the generating relations. -/
def Basic : Prop :=
  ∀ X, S.rel X → ∀ h, Acyclic (R.apply X h)

variable {X Y : S.Tw.Obj} {k : ℤ}

theorem reads_iff (hx : Cover X R.dom) : R.reads X k ↔ Eff (R.apply X hx) k :=
  ⟨by rintro ⟨_,e⟩; exact e, fun e => ⟨hx,e⟩⟩

theorem cover (x : R.reads X k) : Cover X R.dom := x.choose

theorem Valid.basic {R : S.Reading D} (h : R.Valid) : R.Basic :=
  fun X e => h X (S.null_of_rel e)

theorem reads_of_gap (hx : Cover X R.dom) (g : ∀ i, X.shift i ≠ k) :
    R.reads X k :=
  ⟨hx,eff_of_gap g⟩

theorem reads_shift (n : ℤ) :
    R.reads (tw.sh X n) k ↔ R.reads X (k-n) :=
  exists_congr fun (hx : Cover X R.dom) =>
    eff_shift ((tw.shift (scope _ X hx) n).map (map R.eval))

theorem valid_iff :
    R.Valid ↔ ∀ Z : (cpx (FullDom R.dom)).Obj, S.nullOn R.dom Z →
      Acyclic ((map R.eval).obj Z) :=
  ⟨fun h Z a => h _ a (cover_map_inc Z), fun h X a hx => h (scope _ X hx) a⟩

theorem Valid.reads_iff_of_unit [RoofLaw] {R : S.Reading D} (h : R.Valid)
    (hx : Cover X R.dom) (hy : Cover Y R.dom)
    (f : X ⟶ Y) (u : IsIso (S.q.h.map f)) :
    R.reads X k ↔ R.reads Y k := by
  obtain ⟨X,rfl⟩ := (cover_iff _ _).mp hx
  obtain ⟨Y,rfl⟩ := (cover_iff _ _).mp hy
  rw [R.reads_iff hx,R.reads_iff hy,Reading.apply,Reading.apply,
    scope_map_inc,scope_map_inc]
  have := (qff_map_inc R.dom).full
  obtain ⟨g,rfl⟩ := (map (FullDom.inc R.dom)).h.map_surjective f
  obtain ⟨Z,_,t⟩ := (cpx (FullDom R.dom)).triCat.cone g
  have a : S.nullOn R.dom Z :=
    S.null_iff.mpr ((S.q.exact ((map (FullDom.inc _)).exact t)).iso₁_iff.mp u)
  exact eff_iff_of_acyclic ((map R.eval).exact t).ext (R.valid_iff.mp h Z a)

end Reading
end Test
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
Readings and saturation. The witness lemma says that to verify validity
on a particular complex it suffices to cover an additional finite list
of packets. We give an abstract criterion formulated in terms of transporting
counterexamples.
-/

namespace Test

open cpx

variable {ι : Type} (S : Test ι)
  {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]

/-- Given a null complex there is a finite set of packets, such that any
basic reading covering them sends the complex to an acyclic. -/
theorem finite_for_reading (X) (x : S.null X) :
    ∃ L : Set S.Packet, L.Finite ∧ ∀ R : S.Reading D, R.Basic →
      (∀ a ∈ L, R.dom a) → ∃ h, Acyclic (R.apply X h) := by
  obtain ⟨L,f,w⟩ := thick_has_finiteScope S.rel X x
  refine ⟨L,f,fun R b d => ?_⟩
  obtain ⟨h,t⟩ := w R.dom d
  exact ⟨h,t _ (thick_acyclic.comap (map R.eval).exact)
    (fun Y y => b _ y (cover_map_inc Y))⟩

namespace Reading
variable {S}

/-- Covered but not sent to an acyclic. -/
def Bad (R : S.Reading D) (X : S.Tw.Obj) : Prop :=
  ∃ h, ¬Acyclic (R.apply X h)

theorem valid_of_raise (R : S.Reading D)
    (raise : ∀ X, S.null X → R.Bad X → ∀ L : Set S.Packet, L.Finite →
      ∃ R' : S.Reading D, R'.Basic ∧ (∀ a ∈ L, R'.dom a) ∧ R'.Bad X) :
    R.Valid := by
  intro X x h
  by_contra b
  obtain ⟨L,f,t⟩ := S.finite_for_reading (D := D) X x
  obtain ⟨R',g,d,h',b'⟩ := raise X x ⟨h,b⟩ L f
  exact b' (t R' g d).choose_spec

end Reading
end Test
end OAI.NumberTheory.Langlands.LatticeModifications
