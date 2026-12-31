module

public import OAI.NumberTheory.Langlands.PlacePt.PointRational
public import OAI.NumberTheory.Langlands.LField.Closure
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin

/-!
# Forgetting motion data on place points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open BlochKato.TP


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

namespace PlacePt

def pinPoint (x : PlacePt K) : PinPoint :=
  ⟨x.abv, x.rational, fun _ ↦ (x.rational_abv _).symm⟩

@[simp] lemma pinPoint_abv (x : PlacePt K) : x.pinPoint.abv = x.abv := rfl
@[simp] lemma pinPoint_rational (x : PlacePt K) : x.pinPoint.rational = x.rational := rfl

@[simp] lemma pinPoint_place (x : PlacePt K) (F : LField) :
    x.pinPoint.place F = x.place F.base := by
  apply Place.ext
  intro a
  rw [PinPoint.abv_place, pinPoint_abv]
  refine (x.place_abv _ _ _ ?_).symm
  rw [← F.base_emb F.base.finite, F.base.bar_emb]

lemma pinPoint_smul (x : PlacePt K) (z : TimeGroup K) :
    (z • x).pinPoint = TimeGroup.gal K z • x.pinPoint := by
  ext a
  rw [PinPoint.abv_smul, pinPoint_abv, pinPoint_abv]
  simpa using x.abv_smul z ((TimeGroup.gal K z)⁻¹ a)

end PlacePt

namespace BlochKato.TP.Pin

lemma continuous_pinPoint (p : Pin) : Continuous (fun x : PlacePt K ↦ p x.pinPoint) := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_const (y := p x.pinPoint) |>.congr
  filter_upwards [(isOpen_placeFiber K F.base (x.place F.base)).mem_nhds
    (mem_placeFiber .. |>.mpr rfl)] with y hy
  exact h (by simpa using (show y.place F.base = _ from hy).symm)

lemma Through.down_pinPoint {p : Pin} {F : LField} (h : p.Through F) (x : PlacePt K) :
    p.down F (x.place F.base) = p x.pinPoint := by
  rw [← x.pinPoint_place, h.down]

end BlochKato.TP.Pin
end OAI.NumberTheory.Langlands
