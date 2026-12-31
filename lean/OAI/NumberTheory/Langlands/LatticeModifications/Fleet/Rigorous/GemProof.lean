module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gilt
import OAI.NumberTheory.Langlands.LatticeModifications.Station.Carat
import OAI.NumberTheory.Langlands.LatticeModifications.Brake

/-!
# Gearing the archimedean samples to the capsule
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Station Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {f : Fleet R p}

theorem Fleet.Rigorous.gems [VelocityKit.{0}] [BT.AptAPI.{0}]
    (rig : f.Rigorous) (hc : f.Clarity l) (hf : f.Flaps l) :
    Fleet.Gems.{u} f l := by
  let q := f.gears S.chassis
  intro I U _ y r A hr
  constructor
  · have h : ∀ᶠ i in U.f, ∀ b ∈ A, 1 ≤ r.bead q i b :=
      (eventually_all_finset _).mpr fun b hb => (hr.flight.big _ hb).density_high _ _
    filter_upwards [h] with i hi
    exact Finset.one_le_prod₀ hi
  let δ (m : ℕ) := (m+1:ℝ)⁻¹/4
  let T m := (set_up hf hr (by unfold δ; positivity : 0 < δ m)).some
  let o : r.Dots U q A := ⟨fun m => (T m).grid, fun m => (T m).mem,fun m => (T m).count⟩
  refine ⟨o,?_⟩
  intro C _ _ _ _ _ _ _ D hD P d t ht
  refine Polishable.gem ?_ ?_ (fun one fast => gem_ratio f D P d t hr one fast)
  · intro n ε he
    obtain ⟨S⟩ := set_up hf hr he
    filter_upwards [S.gilt rig hc hr hD P t ht n (sub_one_lt _)] with i hi x hx
    exact (hi x hx).2
  · intro m n
    have ha : 1-(m+1:ℝ)⁻¹/2 < 1-δ m := by
      unfold δ
      linarith [show 0 < (m+1:ℝ)⁻¹ by positivity]
    filter_upwards [(T m).gilt rig hc hr hD P t ht n ha] with i hi x hx
    exact (hi x hx).1

end OAI.NumberTheory.Langlands.LatticeModifications
