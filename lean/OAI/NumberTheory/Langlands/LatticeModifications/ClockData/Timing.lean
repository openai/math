module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Prescribing effective widths with one color

For folded chambers including auxiliaries. Every desired ray realized;
even every sufficiently small multiple. No need reserve spares in the
palette just to accommodate the auxiliary interval.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
open Real Filter Topology

variable {Leg : Type}

structure Intent (c : ClockData Leg) (l : List Leg) (p : ℝ) (w : c.Panel → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  inc : l.Pairwise fun i k => w (.inl i) < w (.inl k)
  ratio : ∀ i k, w (.inl i) < p * w (.inl k)

variable {c : ClockData Leg}

private def walk (w : c.Panel → ℝ) (t : ℝ) (i : Leg) (j : Fin (c.jumps i)) : ℝ :=
  w (.inl i)/2 + t * (j.val - (j.rev.val : ℝ))

private def rest (w : c.Panel → ℝ) (t : ℝ) (i : c.Aux) (j : Fin 2) : ℝ :=
  5/4 + t * w (.inr i) * j.val

private def lengths (w : c.Panel → ℝ) (t : ℝ) (i : c.Panel) : Fin (c.num i) → ℝ :=
  match i with
  | .inl a => fun b => t * walk w t a b
  | .inr a => rest w t a


variable {w : c.Panel → ℝ} {l : List Leg} {p : ℝ}

private theorem lengths_mono (h : Intent c l p w) {t : ℝ} (ht : 0 < t) (i) :
    StrictMono (lengths w t i) := by
  cases i with
  | inl a =>
    intro j k hj
    have hjv : (j.val : ℝ) < k.val := by exact_mod_cast hj
    have hjr : (k.rev.val : ℝ) < j.rev.val := by exact_mod_cast Fin.rev_lt_rev.mpr hj
    exact mul_lt_mul_of_pos_left
      (add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub hjv hjr) ht) _) ht
  | inr a =>
    intro j k hj
    have hjv : (j.val : ℝ) < k.val := by exact_mod_cast hj
    exact add_lt_add_right (mul_lt_mul_of_pos_left hjv (mul_pos ht (h.pos (.inr a)))) _

private theorem lengths_rat (hw : ∀ i, ∃ r : ℚ, (r : ℝ) = w i)
    {t : ℝ} (ht : ∃ r : ℚ, (r : ℝ) = t) (i j) :
    ∃ r : ℚ, (r : ℝ) = lengths w t i j := by
  obtain ⟨s,rfl⟩ := ht
  obtain ⟨r,e⟩ := hw i
  cases i with
  | inl a =>
    exact ⟨s * (r/2 + s*(j.val - (j.rev.val : ℚ))), by simp [lengths, walk, e]⟩
  | inr a =>
    exact ⟨5/4 + s*r*j.val, by simp [lengths, rest, e]⟩


variable [Finite Leg]

@[mk_iff] private structure Margin (w : c.Panel → ℝ) (p t : ℝ) : Prop where
  leg (i j) : 0 < walk w t i j
  aux (i j) : rest w t i j ∈ Set.Ioo 1 (exp (1/2))
  band (i j k) : walk w t i j < exp c.band * walk w t i k
  period (i j a b) : walk w t i j < p * walk w t a b
  order (i j a b) : w (.inl i) < w (.inl a) → walk w t i j < walk w t a b

private theorem Intent.margin (h : Intent c l p w) :
    ∀ᶠ t in 𝓝 0, Margin w p t := by
  simp only [margin_iff, Set.mem_Ioo, eventually_and, eventually_all]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ContinuousAt.eventually_lt continuousAt_const (by unfold walk; fun_prop)
      (by simp [walk, h.pos])
  · intro i j
    exact ⟨ContinuousAt.eventually_lt continuousAt_const (by unfold rest; fun_prop)
        (by norm_num [rest]),
      ContinuousAt.eventually_lt (by unfold rest; fun_prop) continuousAt_const
        (by simp [rest]; linarith [add_one_le_exp (1/2)])⟩
  · intro i j k
    refine ContinuousAt.eventually_lt (by unfold walk; fun_prop) (by unfold walk; fun_prop) ?_
    simpa [walk] using lt_mul_of_one_lt_left (half_pos (h.pos (.inl i))) (one_lt_exp_iff.mpr c.band_pos)
  · intro i j a b
    refine ContinuousAt.eventually_lt (by unfold walk; fun_prop) (by unfold walk; fun_prop) ?_
    simp only [walk, zero_mul, add_zero]
    linarith [h.ratio i a]
  · intro i j a b hi
    refine ContinuousAt.eventually_lt (by unfold walk; fun_prop) (by unfold walk; fun_prop) ?_
    simp only [walk, zero_mul, add_zero]
    linarith only [hi]


theorem Intent.single (h : Intent c l p w) (hp : 0 < p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ a, c.Strict l a ∧ c.Spread (log p) a ∧
      c.span (c.len a) = t • w ∧
      ((∀ i, ∃ r : ℚ, (r : ℝ) = w i) → (∃ r : ℚ, (r : ℝ) = t) → c.RatLen a) := by
  filter_upwards [h.margin.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t m (ht : 0 < t)
  have pos (i j) : 0 < lengths w t i j := by
    cases i with
    | inl => exact mul_pos ht (m.leg _ _)
    | inr => exact one_pos.trans (m.aux _ _).1
  let a : c.Color := fun k => log (lengths w t k.1 k.2)
  have eq (k) : c.len a k = lengths w t k.1 k.2 := exp_log (pos _ _)
  have bound (i j e k) (b : ℝ) (h : walk w t i j < exp b * walk w t e k) :
      c.time a (.inl i) j - c.time a (.inl e) k < b := by
    apply exp_lt_exp.mp
    rw [exp_sub]
    change c.len a ⟨.inl i,j⟩ / c.len a ⟨.inl e,k⟩ < _
    rw [eq, eq, div_lt_iff₀ (pos _ _)]
    change t*walk w t i j < exp b * (t*_)
    rw [mul_left_comm]

    exact mul_lt_mul_of_pos_left h ht
  refine ⟨a, ⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_⟩
  · exact fun _ _ _ h' => log_lt_log (pos _ _) (lengths_mono h ht _ h')
  · exact fun i j k => bound i j i k _ (m.band i j k)
  · intro i
    have margin (j : Fin 2) : c.time a (.inr i) j ∈ Set.Ioo 0 (1 / 2) :=
      ⟨log_pos (m.aux i j).1, (log_lt_iff_lt_exp (pos _ _)).mpr (m.aux i j).2⟩
    linarith only [(margin 0).1, (margin 1).2, c.auxCap.property]
  · refine h.inc.imp fun hi j k => log_lt_log (pos _ _) ?_
    exact mul_lt_mul_of_pos_left (m.order _ j _ k hi) ht
  · exact fun i j e k => bound i j e k _ (by rw [exp_log hp]; exact m.period i j e k)
  · ext x
    cases x with
    | inl i =>
      rw [span_inl, eq, eq]
      change t*walk _ _ i (c.onsetLeg i) + t*walk _ _ i _ = t * _
      simp only [walk, Fin.rev_rev]; ring
    | inr i =>
      rw [span_inr, eq, eq]
      simp [lengths, rest]
  · intro hw rt k
    rw [eq]
    exact lengths_rat hw rt _ _

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
