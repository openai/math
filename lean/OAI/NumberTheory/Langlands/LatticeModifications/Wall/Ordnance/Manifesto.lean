module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Loss

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


variable {ρ : Type} [Finite ρ] {m : Interval}
    {p : Freight b d f}

/-- One exchange's wall verdict between prices at L and prices at R.
Joint stage d lives on R geometry (with more widths). Read at
acknowledged shipping legs from L and standard local width-change leg
from R. -/
def Freight.Bridge
    {c : B.ChartBook ρ} (p : Freight b d f)
    (g : (ρ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (m : Interval) (u : b.Prices) (v : c.Prices) :=
  ∀ (s : b.Spot → ℂ) (t : c.Spot → ℂ), u = s → v = t →
    ∀ᶠ X : A.Rig in atTop, ∀ᶠ Y : B.Rig in atTop,
    ∀ {x : b.shelf.Active X} {y : c.shelf.Active Y} {z : d.shelf.Active Y}
      (i : Freighter f x z), p.ships i →
    ∀ (j : Freighter (Y := Y) (X := Y) (.plain _ g) y z),
      j.map.fee = LinearMap.id →
      (fun M : Meter (d.q Y) =>
        s ⟨_,x,i.meter M⟩ - m.ratio * t ⟨_,y,j.meter M⟩)
        ∈ m.loss (d.q Y)

def ChartBook.Close (d : B.ChartBook τ) (m : Interval) (u v : d.Prices) :=
  u - m.ratio • v ∈ (Tour.id d).loss m


lemma ChartBook.Close.rig {s t : d.Spot → ℂ} (h : d.Close m s t) :
    ∀ᶠ Y : B.Rig in atTop, ∀ z : d.shelf.Active Y,
      (fun M => s ⟨_,z,M⟩ - m.ratio * t ⟨_,z,M⟩) ∈ m.loss (d.q Y) := by
  obtain ⟨F,h⟩ := h
  change ((fun u : d.Spot => (F ⟨_,u.active⟩).val u.meter) : d.Prices) =
    ((fun u => s u - m.ratio * t u) : d.Prices) at h
  filter_upwards [(ChartBook.in_season _).mp (Germ.coe_eq.mp h)] with Y h z
  rw [← show (F ⟨_,z⟩).val = _ from funext (h z)]
  exact (F ⟨_,z⟩).prop

lemma ChartBook.Close.exact {u v : d.Prices} (h : d.Close m u v) (hm : m ≠ .wall) :
    u = m.ratio • v := by
  unfold ChartBook.Close at h
  rwa [Tour.loss_bot _ _ hm,Submodule.mem_bot,sub_eq_zero] at h

lemma Quote.Leg.same
    {X Y} {x : b.shelf.Active X} {y : d.shelf.Active Y}
    {j k : Freighter f x y}
    (h : j.map.fee = k.map.fee) : j = k := by
  have h : j.map = k.map := Counter.Map.ext (j.base.trans k.base.symm) h
  cases j; cases k; cases h; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
