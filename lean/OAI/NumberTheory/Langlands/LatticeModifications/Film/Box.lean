module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Paper
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab

namespace Film
variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

/-- Range of prices & translated evaluations. See also PriceBox. -/
structure Box (L : Lab ι) (y : ι → ℝ) (r : ℝ)
    (z x : ι → ℂ) (l : List (ι → ℝ)) (m a : ℝ) : Prop where
  unit : 0 < a
  aspect : 0 ≤ m
  ok : z ∈ L.ctube
  lower : L.Le (a • y) (im z)
  point : L.FitsC (x+z) (m • im z)
  asks : ∀ t ∈ l, L.Fits ((a*r) • t) (im z)

lemma Box.map {y r z x l m a} (b : Box L y r z x l m a)
    {p : Route ι κ} (h : p.Safe L M) (o : p 0 = 0) :
    Box M (p.vec y) r (p z) (p.lin x) (l.map p.vec) m a := by
  refine ⟨b.unit,b.aspect,h.maps_closed b.ok,?_,?_,?_⟩
  · rw [p.formula z,o,zero_add,p.im_lin,← map_smul]
    exact h.le b.lower
  · rw [p.formula z,o,zero_add,p.im_lin,← map_add,← map_smul]
    exact h.fitsC b.point
  · intro t ht
    obtain ⟨t,ht0,rfl⟩ := List.mem_map.mp ht
    rw [p.formula z,o,zero_add,p.im_lin,← map_smul]
    exact h.fits (b.asks t ht0)

end Film
end OAI.NumberTheory.Langlands.LatticeModifications
