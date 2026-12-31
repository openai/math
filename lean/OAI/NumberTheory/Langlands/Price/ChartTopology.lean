module

public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Comparison


/-!
# The topology is that of the deformation charts

Supplement. `Deformation` is available via `deformation_closed`.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology
open scoped Real

variable {C : TriCat.{0}} {P Q : Price C}

/-- Q lies in the open unit charge chart centered at P. -/
@[expose] def InChart (P Q : Price C) : Prop :=
  P.Disp Q (1/2) ∧ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ P.Error Q.Z ε

theorem Complete.inChart [Deformation] (cp : P.Complete) {W : C → ℂ}
    (w : IsCharge W) (small : ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ P.Error W ε) :
    ∃ Q : Price C, Q.Complete ∧ P.InChart Q ∧ Q.Z = W ∧
      ∀ R, P.InChart R → R.Z = W → R = Q := by
  obtain ⟨ε,e,b,z⟩ := small
  obtain ⟨Q,c,rfl,d⟩ := Deformation.exists_price P W ε cp w e b z
  have g := d.mono (arc_lt b).le
  exact ⟨Q, c, ⟨g, ε, e, b, z⟩, rfl, fun R h => (h.1.symm.trans g).eq (by norm_num)⟩

theorem InChart.tendsto_iff [Deformation] (h : P.InChart Q)
    {ι : Type*} {l : Filter ι} {q : ι → Price C} :
    Tendsto q l (𝓝 Q) ↔
      (∀ᶠ i in l, P.InChart (q i)) ∧
      ∀ δ > 0, ∀ᶠ i in l, ∀ X, ‖(q i).Z X - Q.Z X‖ ≤ δ * P.mass X := by
  obtain ⟨g, ε, e, b, z⟩ := h
  let d := Real.arcsin ε / π
  have d₀ : 0 ≤ d := arc_nonneg e
  have d₁ : d < 1/2 := arc_lt b
  have k : P.Disp Q d := g.improve_arc z e b (by unfold d at d₁; linarith)
  have gap := sub_pos.mpr b
  constructor
  · intro t
    have c : 0 < Real.cos (π*d) := cos_pi_mul_pos (by rwa [abs_of_nonneg d₀])
    have op (δ) (hd : 0 < δ) :
        ∀ᶠ i in l, ∀ X, ‖(q i).Z X - Q.Z X‖ ≤ δ * P.mass X := by
      filter_upwards [t.eventually (eventually_error Q
        (mul_pos (div_pos hd (by linarith : 0 < 1 + ε)) c))] with i u X
      apply (u X).trans
      rw [mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (k.mass_upper d₀ d₁ z X) (by positivity))
      rw [← mul_assoc, div_mul_cancel₀ _ (by linarith)]
    refine ⟨?_, op⟩
    filter_upwards [op _ (half_pos gap),
      Price.tendsto_iff.mp t _ (sub_pos.mpr d₁)] with i u v
    refine ⟨(k.trans v.disp).mono (by linarith), (1-ε)/2 + ε,
      by linarith, by linarith, fun X => ?_⟩
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (u X) (z X))
  · rintro ⟨c, op⟩
    have m := Deformation.mass_lower e (g.mono (by norm_num)) z
    apply tendsto_of_error (by linarith : d + 1/2 < 1) (c.mono fun _ i => k.symm.trans i.1)
    intro δ hd
    filter_upwards [op _ (mul_pos hd gap)] with i u X
    exact (u X).trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (m X) hd.le))

end OAI.NumberTheory.Langlands.Price
