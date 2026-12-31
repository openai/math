module

public import OAI.NumberTheory.Langlands.Price.Vertex.VertexDef
public import OAI.NumberTheory.Langlands.Price.SumPrice
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.ScaleDef
public import OAI.NumberTheory.Langlands.Price.Rotation
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# The vertex theorem from pointwise price
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Real CategoryTheory Limits

variable {ι : Type} [Fintype ι] {C : TriCat.{0}} {D : ι → TriCat.{0}}
  {P : Price C} {Q : ∀ i, Price (D i)} {F : ∀ i, C ⥤ D i}
  {k α : ι → ℝ} {lo hi : ℝ}

/-- Given the pointwise price at common central phase shift,
obtain the vertex rotated price. -/
theorem SumPrice.exists_vertex [Deformation]
    (s : P.SumPrice (fun i => (Q i).scale (k i) ((lo+hi)/2)) F)
    (c : P.Complete) (hk : ∀ i, 0 < k i) (ha : ∀ i, α i ∈ Set.Icc lo hi)
    (hw : hi-lo ∈ Set.Ico 0 1)
    (mass : ∀ {Q β d R}, Rotation P Q F β d R → ∀ X,
      Real.cos (Real.pi*d) * P.mass X ≤ R.mass X ∧ R.mass X ≤ P.mass X) :
    ∃ R, Vertex R Q F k α lo hi := by
  let m := (lo+hi)/2
  let d := (hi-lo)/2
  let β i := α i - m
  have b (i) : |β i| ≤ d := by
    obtain ⟨_,_⟩ := ha i
    unfold β d m
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨R,h⟩ := s.exists_rotation c (by unfold d; linarith [hw.1])
    (by unfold d; linarith [hw.2]) b
  have sm (X) : P.mass X = ∑ i, k i * (Q i).mass ((F i).obj X) := by
    rw [s.mass]
    exact Finset.sum_congr rfl fun i _ => (Q i).scale_mass (hk i) _ _
  have sh (p X) : P.High p X ↔ ∀ i, (Q i).High (p-m) ((F i).obj X) :=
    s.high.trans (forall_congr' fun i => (Q i).scale_high _ _ _ _)
  have sl (p X) : P.Low p X ↔ ∀ i, (Q i).Low (p-m) ((F i).obj X) :=
    s.low.trans (forall_congr' fun i => (Q i).scale_low _ _ _ _)
  refine ⟨R, {
    exact := s.exact
    complete := h.complete
    pos := hk
    range := ha
    spread := hw
    charge := ?_
    le_mass := ?_
    mass_le := ?_
    high := ?_
    low := ?_
    of_high := ?_
    of_low := ?_
    single_high := ?_
    single_low := ?_
  }⟩
  · intro X
    rw [h.charge]
    refine Finset.sum_congr rfl fun i _ => ?_
    have r : ray (α i) = ray (β i) * ray m := by rw [← ray_add, sub_add_cancel]
    rw [(Q i).scale_Z (hk i), r]
    unfold m
    ring
  · intro X; rw [← sm]; exact (mass h X).1
  · intro X; rw [← sm]; exact (mass h X).2
  · intro p X a
    rw [show p-hi = p-d-m by unfold d m; ring, ← sh]
    exact h.disp.symm.high a
  · intro p X l
    rw [show p-lo = p+d-m by unfold d m; ring, ← sl]
    exact h.disp.symm.low l
  · intro p X a
    rw [show p-lo = p+d-m by unfold d m; ring, ← sh] at a
    simpa using h.disp.high a
  · intro p X l
    rw [show p-hi = p-d-m by unfold d m; ring, ← sl] at l
    simpa using h.disp.low l
  · intro i X z p
    rw [(h.single i z p).1, scale_high, show p-β i-(lo+hi)/2 = p-α i by unfold β m; ring]
  · intro i X z p
    rw [(h.single i z p).2, scale_low, show p-β i-(lo+hi)/2 = p-α i by unfold β m; ring]

end OAI.NumberTheory.Langlands.Price
