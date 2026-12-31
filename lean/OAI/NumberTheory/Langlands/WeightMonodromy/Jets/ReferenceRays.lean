module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Projector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Geometry
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-!
# Reference ramps are rays

Shortening preserves the finite reading condition, while
the limiting order it gives must be equality by rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open Analysis.Langlands

open EN Thick NumberField _root_.Filter

variable {K : GField} {p : ℕ} [Fact p.Prime] {σ : K →+* Cp p}

section finite

variable {G : Geo finiteKit} {A : Lab finiteKit} {x : State G A}

private lemma short_low (hx : LowAll x 0) (r : ℝ) :
    LowAll (interp 0 x r) 0 :=
  fun B f => (lowAll_zero G A B f).interp (hx B f) _

variable {S : Slots G K} {J : Band K.G} {s : Set Square.Angle} {n : ℕ} {t r : ℝ}
  {f : A → 𝓞 K}

private lemma short_box (g : S.Geometry σ) (a : 0 ≤ r) (b : r ≤ 1)
    (hx : LowAll x 0) (h : (S.box J s n t).Reads x f) :
    (S.box J s n (r * t)).Reads (interp 0 x r) f := by
  have hp := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ) < p)
  obtain ⟨i, hi⟩ := exists_nat_gt (J.span / Real.log p)
  obtain ⟨k, hk⟩ := exists_nat_gt (t / Real.exp J.left / Real.log p)
  have hf := g.box_fits s n (k := k) ((div_le_iff₀ hp).mp hi.le)
    ((div_le_iff₀ (Real.exp_pos _)).mp ((div_le_iff₀ hp).mp
      ((hk.trans (lt_add_one _)).le)))
  obtain ⟨hf', e⟩ := (g.box_contracts J s n t a b).atFit hf
  rw [hf'.rep.reads_iff (short_low hx _), ← e]
  refine Emit.interp ?_ ((hf.rep.reads_iff hx).mp h) _
  nth_rw 2 [← anchor_zero]
  exact (lowAll_zero G A _ _).emit

private lemma short_ramp (g : S.Geometry σ) (a : 0 ≤ r) (b : r ≤ 1)
    (hx : LowAll x 0) (h : (S.ramp J s n t).Reads x f) :
    (S.ramp J s n (r * t)).Reads (interp 0 x r) f := by
  unfold Slots.ramp Slots.step at *
  generalize Finset.range n = d at *
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i _ _ ih =>
    rw [Finset.sup_insert, Echo.reads_sup] at h ⊢
    refine ⟨?_, ih h.2⟩
    rw [Slots.slope, mul_assoc]
    exact short_box g a b hx h.1

end finite

variable {gs : ℕ → Geo finiteKit} {G : Geo kit} [EmCore G]
  {L : GeoLimit gs G} [GeoULResults L]
  {S : ∀ j, Slots (gs j) K}
  {q : Nat.Primes} {D : ℝ} {J : Band K.G} {w t t' r : ℝ}
  {y Y : Em G (tile K q D).label}

theorem Candidate.ray (g : ∀ᶠ j in U.f, (S j).Geometry σ)
    (h : Candidate L S q D J w t Y) (h' : Candidate L S q D J w t' y)
    (a : 0 ≤ r) (b : r ≤ 1) (e : t' = r * t) (ht : 0 < t) (ht' : 0 < t') :
    interp 0 Y.state r = y.state := by
  have he : y ≤ interp 0 Y r := by
    apply h'.le
    obtain ⟨xs, hx, hr⟩ := h.tests
    rw [Em.state_interp, Em.state_zero]
    refine ⟨_, (L.zero _).interp hx r, ?_⟩
    filter_upwards [g, hr] with j gj hj
    refine ⟨short_low hj.1 r, ?_⟩
    rw [e, mul_assoc]
    exact short_ramp gj a b hj.1 hj.2
  have eq : y = interp 0 Y r := by
    refine eq_of_le_of_rk_ge he ?_
    rw [h'.rank ht']
    change lon _ ≤ _
    rw [Em.state_interp, Em.state_zero, lon_interp _ _ a b, lon_zero, mul_zero, zero_add]
    change r * rk Y ≤ _
    rw [h.rank ht, e]
    exact le_of_eq (by ring)
  rw [eq, Em.state_interp, Em.state_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
