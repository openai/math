module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalInterpolation
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Switch.GenericParameter
import OAI.NumberTheory.Vojta.Unbounded.Switch.PlaceSums

/-!
# Choosing an interpolation

We combine the state data and precision bounds to obtain one parameter,
with local comparisons from a chosen source selector to the pullbacks
`g j t / (t - state)`. Their log cost has small weighted sum.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Transcendence.Arith Real Filter

variable {s : Stage} {I : Type} {J : Finset s.K} {x : I → s.K}
variable {S : ∀ i, Finset (Place (s.F i))}
variable {σ : J → Bool} {a : Bool} {g : J → s.K → s.K}

private lemma ev_coord_state (t : s.K) :
    ∀ᶠ i in s.u, ∀ b : Bool,
      s.ev (coord (some (state b)) t) i = s.ev t i - state b := by
  filter_upwards [s.ev_one, s.ev_sub t 1] with i h1 h
  intro b
  cases b <;> simp [coord, h, h1]

private lemma choose_at_states (hc : NegligibleFieldCost s.u s.H s.F) (hS : Admissible x S)
    (hne : ∀ j ∈ J, j ≠ 0) (sel : ∀ i, Place (s.F i) → J)
    {w : ∀ i, Place (s.F i)} (hw : ∀ i, (w i).IsInf)
    (ha : ∀ᶠ i in s.u, σ (sel i (w i)) = a)
    (hg : AtStates σ a g)
    {G : s.K → Prop} (hG : ∀ᶠ t in cocountable, G t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, G t ∧ ∃ q : ∀ i, Place (s.F i) → ℝ, ∀ᶠ i in s.u,
      Parameter (S i) (w i) (σ ∘ sel i) (q i) (ε * s.H i) (s.ev t i) ∧
      ∀ v ∈ S i,
        v.abv (s.ev (sel i v) i) ≤
          v.abv (s.ev (g (sel i v) t) i) * exp (Gauge.arch v (log 4)) := by
  -- Index specializations at both states, and infinity for the repeated state.
  let L := J ⊕ {j : J // σ j = a}
  let f : L → J := Sum.elim id Subtype.val
  let z : L → Option s.K := Sum.elim (fun j => some (state (σ j))) (fun _ => none)
  have hspec : ∀ l, Specializes (z l) (g (f l)) (f l) := by
    rintro (j | j)
    · exact hg.1 j
    · exact hg.2 j.1 j.2
  choose p hp hcompare using fun l =>
    precision_specializes hS (hspec l) (hne _ (f l).2)
  obtain ⟨q, hq, hpq⟩ := precision_upper hp
  obtain ⟨t, ⟨ht, hcompare⟩, hparam⟩ :=
    generic_parameter hc hS hw (fun i => σ ∘ sel i) hq hε
      (hG.and (eventually_all.mpr hcompare))
  refine ⟨t, ht, q, ?_⟩
  filter_upwards [ha, hparam, s.ev_inv t, ev_coord_state t, eventually_all.mpr hcompare]
    with i he hparam hinv hstate hcompare
  refine ⟨hparam, fun v hv => ?_⟩
  -- At this place the selected index has a specialization that is close.
  have hl : ∃ l : L, f l = sel i v ∧
      v.abv (s.ev (coord (z l) t) i) ≤ exp (-q i v) := by
    rcases eq_or_ne v (w i) with rfl | h
    · refine ⟨Sum.inr ⟨_, he⟩, rfl, ?_⟩
      simpa only [← hinv] using! hparam.closeInfinity
    · refine ⟨Sum.inl (sel i v), rfl, ?_⟩
      simpa only [Function.comp_apply, ← hstate] using! hparam.close v hv h
  obtain ⟨l, e, h⟩ := hl
  rw [← e]
  exact hcompare l v (h.trans (exp_le_exp.mpr (neg_le_neg (hpq l i v))))

public theorem exists_state_interpolation (hc : NegligibleFieldCost s.u s.H s.F)
    (hS : Admissible x S) (hne : ∀ j ∈ J, j ≠ 0)
    (sel : ∀ i, Place (s.F i) → J)
    (hswitch : ∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g t, SwitchTo x σ g t ∧ ∃ E : ∀ i, Place (s.F i) → ℝ, ∀ᶠ i in s.u,
      (∀ v : Place (s.F i), ¬ v.IsInf → v.abv (s.ev t i) ≤ 1) ∧
      (∑ v ∈ S i, v.weight * E i v) ≤ ε * s.H i ∧
      ∀ v ∈ S i,
        v.abv (s.ev (sel i v) i) ≤
          v.abv (s.ev (g (sel i v) t / (t - state (σ (sel i v)))) i) * exp (E i v) := by
  -- Pick a distinguished infinite place; its state stabilizes.
  let w : ∀ i, Place (s.F i) := fun _ => .inf Classical.ofNonempty
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff
    (P := fun a i => σ (sel i (w i)) = a) (f := s.u) |>.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨g, hg, hs⟩ := hswitch a
  obtain ⟨t, ht, q, hok⟩ :=
    choose_at_states (w := w) hc hS hne sel (fun _ => rfl) ha hg hs (half_pos hε)
  refine ⟨g, t, ht, fun i v => log (v.abv (s.ev t i - state (σ (sel i v)))) +
    Gauge.arch v (log 4), ?_⟩
  filter_upwards [hok,
    (s.tends.const_mul_atTop (half_pos hε)).eventually (eventually_ge_atTop (log 4)),
    ev_coord_state t, eventually_all.mpr fun j => s.ev_div (g j t) (t - state (σ j))]
    with i hok hscale hcoord hdiv
  obtain ⟨hp, hcompare⟩ := hok
  refine ⟨hp.integral, ?_, ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib]
    have ha := sum_le_hasMean (Gauge.hasMean_arch (log 4))
      (fun v => Gauge.arch_nonneg v (log_nonneg (by norm_num))) (S i)
    exact (add_le_add hp.cost (ha.trans hscale)).trans (by linarith)
  · intro v hv
    simp only [coord] at hcoord
    have hpos := v.abv.pos (hp.avoids (σ (sel i v)))
    rw [hdiv, hcoord, map_div₀, exp_add, exp_log hpos, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    exact hcompare v hv

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
