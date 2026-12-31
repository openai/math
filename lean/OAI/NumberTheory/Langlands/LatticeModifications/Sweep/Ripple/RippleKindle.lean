module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kindle

/-!
# Reading the X graph at zero
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology Peak Probe

namespace Ripple

variable {f : Ripple} {p : Bivar}

lemma wet_flow (hp : f.Fits p) (c : ℚ)
    {q} (w : f.Wet c q) :
    Wrapped q (ev p 0 0) :=
  Wrapped.limit (panel_zero p (c:ℂ))
    ((fit_eventually hp c w).mono fun _ hv => .single hv)

variable {M G : Type*} [PricingAPI] {X : Dial}

/-- A spark to any tolerance, on each piece of a fitting subdivision
with the mask splitting property. Bigger width slope for ignition is
allowed. No quantitative control needed for passage to the germ. -/
theorem ignite_origin [PinionAPI] {meter : Meter} {d : ℕ} {y : ℝ}
    {χ : X.C.Obj → ℂ} {v : X.C.Obj} {home : Set X.C.Obj}
    (ok : meter.OK) (h : (X.price I).BddCharge χ)
    (box : Rare (@Subtype.val _ home) v)
    {g : M → Ripple} {m} (hp : (g m).Fits p)
    (ignite : ∀ k η ε, 0 < ε → ∃ (c : ℚ) (r : Rain M G),
      Pools g m c r ∧
      ∀ i, (∃ q, (g (r.mask i)).Fits q) ∧
        ∃ b, (g (r.mask i)).Wet b (Flash.Return X
          ⟨d,I,0,meter,k,η,ε,y⟩ home χ v)) :
    ev p 0 0 = χ v := by
  refine leading (d := d) (y := y) ok h box ?_
  intro k η ε pos
  obtain ⟨c,r,pool,l⟩ := ignite k η ε pos
  choose q F using fun i => (l i).1
  rw [pools_origin pool hp F]

  refine Wrapped.avg (fun i _ => ?_) (fun i _ => r.nn i) r.total
  obtain ⟨b,w⟩ := (l i).2
  exact wet_flow (F i) b w

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
