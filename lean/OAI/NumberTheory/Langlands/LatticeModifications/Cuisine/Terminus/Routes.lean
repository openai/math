module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Calibration
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Spotlight
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases

/-!
# Paid train routes through Era moves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {σ : Theme I} {τ : Theme J}
variable {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J}
variable {F : Face} {t : Twin} {p : x.Buttons} {s : ℕ → ℕ} {m : σ.Records}
variable {α : Type}

variable [GeneralizedBooleanAlgebra Z]
variable {H : Face} {n : τ.Records}
variable {D : Map α} {a : Cart x U F m Z α} {b : Cart y V H n Z α}
local notation "X" => x.harbor U F m
local notation "Y" => y.harbor V H n

variable {c : ℝ}

theorem Along.lens
    {p' : y.Buttons} {b : Cart y V F n Z α}
    {j : U.Branch V} {k : Calendar x j y} {plug : (k.harbor F m n).Plugged}
    (hx : Tide.Primed U p s F m) (left : Stop D a)
    (hy : Tide.Primed V p' s F n) (right : Stop D b)
    (e : k.Match m n) (st : k.Stable)
    (rate : m.Rate j.reindex n F c)
    (cross : Cross plug D.wide a.recipe b.recipe)
    (tw : ∀ i, Twinkles k (F.onSlots (D.S i)) (a.torch i) (b.torch i) m n) :
    Along D a b (Bight.lens plug) c := by
  obtain ⟨G⟩ := bridge_lens hx hy e plug
  refine ⟨left,right,⟨G⟩,(Bight.lens_pass ..).mpr cross,?_,?_⟩
  · intro i
    exact (left.account i).lens left.purse.toGeo a.recipe G hx.wide st (right.account i)
      (tw i) b.recipe
  · intro q w
    exact calibrate_lens hx G left.purse.toGeo right.purse.toGeo st rate
      (spotlight hx (left.purse.white w))

theorem Along.rise
    {n : σ.Records} {b : Cart x U H n Z α}
    (hx : Tide.Primed U p s F m) (left : Stop D a)
    (hy : Tide.Primed U p s H n) (right : Stop D b)
    (r : Tide.Rise U F m H n)
    (rate : Theme.Rate U F m.kit m.scale n.scale c)
    (cross : RiseCross x F m n D.wide a.recipe b.recipe)
    (torch : b.torch = a.torch)
    (al : ∀ i, ∀ᶠ j in U.f, (a.torch i j).Aligns (F.onSlots (D.S i)) (m j) (n j)) :
    Along D a b (Bight.rise x U F m H n) c := by
  obtain ⟨G⟩ := bridge_rise hx hy r
  refine ⟨left,right,⟨G⟩,(Bight.rise_pass ..).mpr cross,?_,?_⟩
  · intro i
    have a' := right.account i
    unfold Cart.wage
    rw [torch] at a' ⊢
    exact (left.account i).rise left.purse.toGeo a.recipe G (r.collars hx hy) a' (al i) b.recipe
  · intro q w
    exact calibrate_rise G left.purse.toGeo right.purse.toGeo rate (left.purse.white w)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
