module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! # Identifying range by field points -/

public section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u

/-- If on every field the range is precisely those points satisfying a
certain condition on the support, then the scheme-point range is precisely
the given locus. -/
lemma range_eq_of_field_pt {S : Scheme.{u}} {X Y : SFT S}
    (f : X ⟶ Y) (U : Set Y.X)
    (h : ∀ (K : Type u) [Field K] (s : S.pt K) (y : Y.pt s),
      y ∈ Set.range f.pt ↔ y.val.support ∈ U) :
    Set.range f.hom = U := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let x' : X.pt (X.π.pt (X.X.ptRes x)) := ⟨_, rfl⟩
    have : f.hom (X.X.ptRes x).support ∈ U := (h _ _ (f.pt x')).mp ⟨x', rfl⟩
    simpa using this
  · intro hy
    let y' : Y.pt (Y.π.pt (Y.X.ptRes y)) := ⟨_, rfl⟩
    have hy' : y'.val.support = y := by simp [y']
    obtain ⟨x, hx⟩ := (h _ _ y').mpr (hy'.symm ▸ hy)
    refine ⟨x.val.support, ?_⟩
    exact (congrArg (fun p => Subtype.val p |>.support) hx).trans hy'

end AlgebraicGeometry.SFT
