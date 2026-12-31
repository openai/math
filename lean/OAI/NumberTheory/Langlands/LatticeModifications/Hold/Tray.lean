module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.ExactSends

/-!
# Bare slab
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac Topology
open Supply PIT Cuisine
namespace Hold

variable {I : Type} {M : Machine I}
variable [Serre.Available.{0}]
variable {U : UFrame I} {p : Lamps M} {Z : Type}

def tray (r : Recipe U p Z) (wide : Qty → Prop) (vol : Qty → ℝ)
    (fee : Qty → Z → ℝ) (z : Z) : Slab U p where
  wide := wide
  pay x := vol x - fee x z
  k x a := r.k x a z

variable {s : Station I} {r : Recipe s.U p Z}
  {wide : Qty → Prop} {vol : Qty → ℝ} {fee : Qty → Z → ℝ}

lemma tray_good [GeneralizedBooleanAlgebra Z] (w : Worthy s p vol) (g : r.Good s wide fee)
    {x} (here : wide x) (near : ∀ᶠ t : ℚ in 𝓝[<] 1, wide (t • x)) (z : Z)
    (cv : Tendsto (fun t : ℚ => vol (t • x)) (𝓝[<] 1) (𝓝 (vol x)))
    (cf : Tendsto (fun t : ℚ => fee (t • x) z) (𝓝[<] 1) (𝓝 (fee x z))) :
    (tray r wide vol fee z).GoodAt s x where
  here := here
  near := near
  cont := cv.sub cf
  charge := by
    intro u a _ _ c wide swell
    change c * (vol _ - _) ≤ (len _).sb (r.k u a z)
    rw [mul_sub, ← w.price swell, sub_le_iff_le_add,
      ← Length.sb_add_quot _ (r.k u a z)]
    exact add_le_add le_rfl ((g.earns wide swell).bound z)
  sends hw u v h yr f := g.sends hw u here v h yr f z
  through u v yr f h := g.sends_exact here u v yr f h z

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
