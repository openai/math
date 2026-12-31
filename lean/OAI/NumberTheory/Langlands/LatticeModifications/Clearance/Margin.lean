module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain

/-!
# Internal panel margins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open ClockData

variable {Leg : Type} (c : ClockData Leg)

/-- Available dummy margin at a leg: width minus twice opening length.
At auxiliaries it's the width. -/
def margin (t : c.Color) (i : c.Panel) : ℝ :=
  c.span (c.len t) i - Sum.elim
    (fun j => 2 * c.len t (c.first (.inl j))) (fun _ => 0) i

lemma margin_pos (hold : ∀ i, 0 < (c.onsetLeg i).val) {t} (ht : c.Basic t)
    (i) : 0 < margin c t i := by
  cases i with
  | inl i =>
    let f : Fin (c.jumps i) := ⟨0,c.jumps_pos i⟩
    let l := Real.exp ∘ c.time t (.inl i)
    have mono : StrictMono l := Real.exp_strictMono.comp (ht.mono _)
    change 0 < l (c.onsetLeg i) + l (c.onsetLeg i).rev - 2 * l f
    rw [two_mul]
    exact sub_pos.mpr (add_lt_add_of_lt_of_le (mono (hold i))
      (mono.monotone (Nat.zero_le _)))
  | inr j =>
    let l := Real.exp ∘ c.time t (.inr j)
    have mono : StrictMono l := Real.exp_strictMono.comp (ht.mono _)
    change 0 < l (1 : Fin 2) - l (0 : Fin 2) - 0
    exact sub_pos.mpr (sub_pos.mpr (mono Nat.zero_lt_one))

variable {c} {t : c.Color}

lemma margin_before {i j} (h : c.Before t i j) :
    margin c t (.inl j) <
      c.span (c.len t) (.inl j) - c.span (c.len t) (.inl i) := by
  unfold margin
  gcongr
  change _ < 2 * _
  rw [two_mul]
  exact add_lt_add (Real.exp_lt_exp.mpr (h ..)) (Real.exp_lt_exp.mpr (h ..))

lemma margin_ratio {p : ℝ} (hp : 0 < p) (h : c.Spread (Real.log p) t) (i j) :
    p * margin c t (.inl j) <
      p * c.span (c.len t) (.inl j) - c.span (c.len t) (.inl i) := by
  have aux (r s) :
      Real.exp (c.time t (.inl i) r) < p * Real.exp (c.time t (.inl j) s) := by
    simpa [Real.exp_add, Real.exp_log hp] using Real.exp_lt_exp.mpr
      (sub_lt_iff_lt_add.mp (h i r j s))
  rw [margin, mul_sub]
  gcongr
  change _ < p * (2 * _)
  rw [two_mul,mul_add]
  exact add_lt_add (aux ..) (aux ..)

lemma margin_le (t) (i) : margin c t i ≤ c.span (c.len t) i := by
  apply sub_le_self
  cases i with
  | inl => exact (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  | inr => exact le_rfl

lemma margin_cont (i) : Continuous fun t => margin c t i := by
  have ct (j : c.Jump) : Continuous fun t => c.len t j :=
    (continuous_apply j).rexp
  cases i with
  | inl => exact ((ct _).add (ct _)).sub (continuous_const.mul (ct _))
  | inr => exact ((ct _).sub (ct _)).sub continuous_const

def Domain.Buffered (D : Domain c) (δ : ℝ) : Prop :=
  ∀ t ∈ D.K, ∀ i, δ < margin c t i

open Filter Topology in
theorem Domain.Good.buffer [Finite Leg] {D : Domain c} (h : D.Good)
    (hold : ∀ i, 0 < (c.onsetLeg i).val) :
    ∃ δ > 0, D.Buffered δ := by
  have a (i) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ D.K, δ < margin c t i := by
    obtain ⟨e,ep,he⟩ := h.compact.exists_forall_le' (margin_cont i).continuousOn
      (fun _ ht => margin_pos _ hold (h.basic _ ht) i)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds ep)] with δ hd
    exact fun _ ht => hd.trans_le (he _ ht)
  obtain ⟨δ,b,d⟩ := ((eventually_all.mpr a).and self_mem_nhdsWithin).exists
  exact ⟨δ,d,fun t ht i => b i t ht⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
