module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import OAI.NumberTheory.Vojta.Unbounded.Switch.BelyiChangeOfVariables
public import OAI.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalSteps
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation
import OAI.NumberTheory.Vojta.Unbounded.Switch.Compactness

/-!
# Outside an admissible family, change-of-variables pays joint radical

The valuation comparison transfers to comparisons of units
without errors, since we are outside the place family.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Stage OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
open Real (log)

variable {ι : Type} [Fintype ι] {s : Stage} {x z : ι → s.K} {J : Finset s.K} {e : s.K}
variable {S : ∀ t, Finset (Place (s.F t))}

omit [Fintype ι] in
public lemma rad_le {K : Type} [Field K] [NumberField K] (y : ι → K) (v : Place K) :
    LinearForms.jointRad y v ≤ ArithmeticJacobian.step v := by
  unfold LinearForms.jointRad
  split
  · exact ArithmeticJacobian.step_nonneg _
  · exact le_rfl

private lemma at_spot (h : Linkage x J z e) (hS : Admissible x S)
    (p : Spot s) (hp : ∀ᶠ w in p.l.toFilter, w.2 ∉ S w.1) :
    ∀ᶠ w in p.l.toFilter,
      log (w.2.abv (s.ev e w.1)) + LinearForms.jointRad (fun i => s.ev (z i) w.1) w.2 ≤ 0 := by
  have hesc := p.escapes_of_outside hS hp
  have one : Ultrafield.mk 1 = s.inc 1 := by simp
  have lo (a : s.K) : p.O.valuation a ≤ 1 ↔
      ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev a w.1) ≤ 1 := by
    simpa only [map_one, Pi.one_apply] using p.test_exact hesc (s.mk_ev a) one
  have hi (a : s.K) : 1 ≤ p.O.valuation a ↔
      ∀ᶠ w in p.l.toFilter, 1 ≤ w.2.abv (s.ev a w.1) := by
    simpa only [map_one, Pi.one_apply] using p.test_exact hesc one (s.mk_ev a)
  have val (a : s.K) (ha : p.O.valuation a = 1) :
      ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev a w.1) = 1 := by
    filter_upwards [(lo a).mp ha.le, (hi a).mp ha.ge] with w using le_antisymm
  have hx (i : ι) : p.O.valuation (x i) ≤ 1 := by
    rw [lo]
    filter_upwards [hp, p.proj.eventually hS.poles] with w hw hw' using hw' _ hw i
  rcases h.outside p.O p.rat hx with he | ⟨he, hz⟩
  · rw [← not_le, hi, ← Ultrafilter.eventually_not] at he
    filter_upwards [he, p.proj.eventually (s.ev_ne_zero h.nonzero)] with w hw hw'
    refine (add_le_add (le_refl _) (rad_le _ _)).trans ?_
    have hab : _ < w.2.abv 1 := (not_le.mp hw).trans_eq (map_one _).symm
    exact (log_add_step_le hw' hab).trans (by rw [map_one, Real.log_one])
  · have vals (i : ι) :
        ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev (z i) w.1) = 1 ∧
          w.2.abv (1 - s.ev (z i) w.1) = 1 := by
      refine (val _ (hz i).1).and ?_
      filter_upwards [val _ (hz i).2, p.proj.eventually (s.ev_sub 1 (z i)),
        p.proj.eventually s.ev_one] with w hw hw1 hw2
      rwa [hw1, hw2] at hw
    filter_upwards [(lo e).mp he, eventually_all.mpr vals] with w hw hw'
    rw [LinearForms.jointRad, ite_eq_left hw', add_zero]
    exact Real.log_nonpos (w.2.abv.nonneg _) hw

public lemma outside_bound (h : Linkage x J z e) (hS : Admissible x S) :
    ∀ᶠ t in s.u, ∀ v ∉ S t,
      log (v.abv (s.ev e t)) + LinearForms.jointRad (fun i => s.ev (z i) t) v ≤ 0 := by
  let f (_ : Unit) (w : s.Site) := w.2 ∉ S w.1 →
    log (w.2.abv (s.ev e w.1)) + LinearForms.jointRad (fun i => s.ev (z i) w.1) w.2 ≤ 0
  have hd : Directed (· ≤ ·) f := fun _ _ => ⟨(), le_rfl, le_rfl⟩
  have spots (p : Spot s) : ∃ b, ∀ᶠ w in p.l.toFilter, f b w := by
    use ()
    by_cases hp : ∀ᶠ w in p.l.toFilter, w.2 ∈ S w.1
    · exact hp.mono fun _ hw hn => (hn hw).elim
    · rw [← Ultrafilter.eventually_not] at hp
      exact (at_spot h hS p hp).mono fun _ hw _ => hw
  obtain ⟨_, h⟩ := Spot.compact hd spots
  exact h

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
