module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Activation
public import OAI.NumberTheory.Langlands.WeightMonodromy.Step
public import OAI.NumberTheory.Langlands.WeightMonodromy.MeterAPI

/-!
# Lit slots

Facts useful with the activation interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticIntersections

open EN MT NumberField Analysis.Langlands.Square
open scoped MeasureTheory

variable {B : Bank} {K : GField} {p : ℕ} [Fact p.Prime]

lemma log_card_digit (K : GField) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Real.log (Nat.card (Digit K p n)) =
      Module.finrank ℚ K * (n * Real.log p) := by
  rw [OKMod.card]
  change Real.log (((p ^ n) ^ _ : ℕ) : ℝ) = _
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]

variable [Echo.MeterAPI B] [Echo.API B.geo]
variable {J : Band K.G} {s : Cut} {h : ℝ} {t : ℕ → ℝ} {n : ℕ}
variable {m : Model B} {x : Ω → 𝓞 K}

namespace MT.Model

omit [Echo.API B.geo] in
lemma ear_step {S : Slots B.geo K} (hx : m.Tap (fun _ => 0) x) :
    m.Ear (S.step J s n t) x ↔ ∀ i < n, m.Ear (S.box J s (i+1) (t i)) x := by
  simp only [Slots.step, ear_finset_sup _ _ hx, Finset.mem_range]

end MT.Model

namespace Slots.Active

variable {S : Slots B.geo K} {σ : K →+* Cp p} (a : Active B S σ)
include a

omit [Echo.API B.geo] [Echo.MeterAPI B] in
lemma lit_box (J) (hs : MeasurableSet s) (n) (hh : 0 ≤ h) :
    Echo.Lit B (S.box J s n h) s h := by
  simpa only [max_eq_left hh] using a.lit J hs n h

lemma lit_step (J) (hs : MeasurableSet s) (hh : 0 ≤ h) (ht : ∀ i < n, t i ≤ h) :
    Echo.Lit B (S.step J s n t) s h :=
  (a.lit_box J hs n hh).down (a.step_le_box _ _ ht)

lemma lit_ramp (J) (hs : MeasurableSet s) (n) (hh : 0 ≤ h) :
    Echo.Lit B (S.ramp J s n h) s h :=
  (a.lit_box J hs n hh).down (a.ramp_le_box _ _ _ hh)

lemma full_box (hs : MeasurableSet s) (hx : m.TypeOn s x)
    (r : m.Ear (S.box J s n h) x) :
    m.Ear (S.box J Set.univ n h) x := by
  rw [← Set.union_compl_self s, a.box_union]
  exact r.sup (hx.ear (a.lit _ hs.compl ..))

lemma full_step (hs : MeasurableSet s) (hx : m.TypeOn s x)
    (r : m.Ear (S.step J s n t) x) :
    m.Ear (S.step J Set.univ n t) x :=
  (Model.ear_step r.low).mpr fun i hi =>
    a.full_box hs hx ((Model.ear_step r.low).mp r i hi)

/-- A full-measure box is just a lamp on a digit quotient, whenever it fits. -/
lemma box_eq_lamp (hs : MeasurableSet s) (hh : 0 ≤ h) {b : ℕ}
    (mass : J.mass = Module.finrank ℚ K * (b * Real.log p))
    (fit : (S.box J s n h).Fits (digit K p (b*n))) :
    S.box J s n h = Echo.lamp B (digit K p (b*n)) s h := by
  apply Echo.eq_of_le_len ((a.lit_box _ hs _ hh).le_lamp fit)
  have f := (Echo.lamp_facts B _ hs hh).fee (digit_surjective K p (b*n)) 0
  simp only [Echo.fee,zero_mul,add_zero,log_card_digit] at f
  apply le_of_eq
  rw [f, a.box_len, mass, max_eq_left hh, Nat.cast_mul]
  ring

end Slots.Active

namespace Jets

omit [Echo.API B.geo] [Echo.MeterAPI B] in
lemma Ready.step_cast {D : Jets B.geo p} (r : D.Ready B)
    (K : GField) (σ : K →+* Cp p) (τ : (⊥ : GField) →+* Cp p)
    (a : 𝓞 (⊥ : GField) →+ 𝓞 K) (l u s n t) :
    ((D.slots K σ).step (.Ico l u) s n t).pull a ≤
    (D.slots ⊥ τ).step (.Ico l u) s n t := by
  unfold Slots.step
  rw [Echo.pull_finset_sup]
  exact Finset.sup_mono_fun fun i _ => r.cast _ _ _ a l u s (i+1) (t i)

end Jets
end OAI.NumberTheory.Langlands.WeightMonodromy
