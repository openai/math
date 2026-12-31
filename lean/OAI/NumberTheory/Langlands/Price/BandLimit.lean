module

public import OAI.NumberTheory.Langlands.BandDef
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Limit continuity of the integrated high charge

A midpoint Riemann sum argument with the sample points allowed to
vary, to handle phase atoms.
-/

namespace OAI.NumberTheory.Langlands.Price
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {C : TriCat.{0}} {P : Price C} {W : C → E} {K : ℝ}

private theorem sample (h : P.Capped W K) (X : C) {a b p δ : ℝ}
    (hp : p ∈ Set.Icc a b) (d : b-a ≤ δ) :
    dist (P.bandHigh W a b X) ((b-a) • W (P.upper p X)) ≤
      δ * K * (P.mass (P.lower b X) - P.mass (P.lower a X)) := by
  have ab := hp.1.trans hp.2
  have mono := P.monotone_mass_lower X
  rw [dist_eq_norm, bandHigh_eq, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (h.int X) intervalIntegrable_const,
    mul_assoc, mul_comm δ]
  apply le_trans _ (mul_le_mul_of_nonneg_left (show |b-a| ≤ δ by rwa [
    abs_of_nonneg (sub_nonneg.mpr ab)]) (mul_nonneg h.nn (sub_nonneg.mpr (mono ab))))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le ab]
  intro t ht
  have goal (x y) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
      ‖W (P.upper x X) - W (P.upper y X)‖ ≤ K * (P.mass (P.lower b X) - P.mass (P.lower a X)) := by
    rw [← h.bdd.piece_eq l]
    apply (h.bound _).trans (mul_le_mul_of_nonneg_left _ h.nn)
    rw [P.mass_piece l X]
    exact sub_le_sub (mono hy) (mono hx)
  rcases le_total t p with l|l
  · exact goal _ _ ht.1.le l hp.2
  · rw [norm_sub_rev]
    exact goal _ _ hp.1 l ht.2

private theorem split {S : ℝ → ℝ → Prop} {δ : ℝ} (d : 0 < δ)
    (small : ∀ a b, a < b → b - a ≤ δ → S a b)
    (join : ∀ a c b, S a c → S c b → S a b) (a b : ℝ) (ab : a < b) :
    S a b := by
  obtain ⟨n,h⟩ := exists_nat_gt ((b-a)/δ)
  rw [div_lt_iff₀ d] at h
  induction n generalizing a with
  | zero => simp at h; linarith
  | succ n ih =>
    rcases le_or_gt (b-a) δ with l|l
    · exact small a b ab l
    · push_cast at h
      exact join a (a+δ) b (small _ _ (by linarith) (by linarith))
        (ih _ (by linarith) (by linarith))

public theorem tendsto_bandHigh {I : Type*} {l : Filter I} {D : I → TriCat.{0}}
    {Q : ∀ i, Price (D i)} {V : ∀ i, D i → E} {x : ∀ i, D i}
    {X : C} {M k : ℝ}
    (h : P.Capped W K)
    (g : ∀ᶠ i in l, (Q i).Capped (V i) k)
    (hx : ∀ᶠ i in l, (Q i).mass (x i) ≤ M)
    (t : ∀ p, ∃ v, Tendsto v l (𝓝 p) ∧ Tendsto (fun i => V i ((Q i).upper (v i) (x i))) l
      (𝓝 (W (P.upper p X))))
    (a b : ℝ) :
    Tendsto (fun i => (Q i).bandHigh (V i) a b (x i)) l (𝓝 (P.bandHigh W a b X)) := by
  wlog ab : a < b generalizing a b
  · rcases (not_lt.mp ab).eq_or_lt with e|e
    · simp [e, bandHigh_eq, tendsto_const_nhds]
    · simpa only [bandHigh_eq, intervalIntegral.integral_symm b a] using (this b a e).neg
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,d,hd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * k * M + δ * K * P.mass X < ε / 2 := by
    have td : Continuous (fun δ : ℝ => δ * k * M + δ * K * P.mass X) := by fun_prop
    exact ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi 0)).and
      (td.continuousWithinAt.eventually (gt_mem_nhds (by dsimp; simp; positivity)))).exists
  have H : ∀ r : ℝ, 0 < r → ∀ᶠ i in l,
      dist ((Q i).bandHigh (V i) a b (x i)) (P.bandHigh W a b X) <
      δ*k*((Q i).mass ((Q i).lower b (x i)) - (Q i).mass ((Q i).lower a (x i))) + r +
         δ*K*(P.mass (P.lower b X) - P.mass (P.lower a X)) := by
    revert a b
    refine split d ?_ ?_
    · intro a b ab d r hr
      obtain ⟨p, ap,pb⟩ := exists_between ab
      obtain ⟨v,hv,ht⟩ := t p
      filter_upwards [g, hv.eventually (Icc_mem_nhds ap pb),
        Metric.tendsto_nhds.mp (ht.const_smul (b-a)) r hr] with i gi vi hi
      exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le
        ((dist_triangle _ _ _).trans_lt
          (add_lt_add_of_le_of_lt (sample gi _ vi d) hi))
        (le_trans (dist_comm ..).le (sample h X ⟨ap.le,pb.le⟩ d)))
    · intro a c b h₁ h₂ r hr
      filter_upwards [g,h₁ _ (half_pos hr),h₂ _ (half_pos hr)] with i gi u v
      rw [← gi.bandHigh_add a c, ← h.bandHigh_add a c]
      exact (dist_add_add_le ..).trans_lt ((add_lt_add u v).trans_le (le_of_eq (by ring)))
  filter_upwards [g,hx,H _ (half_pos e)] with i gi m hi
  refine hi.trans ((add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_left ((sub_le_self _ ((Q i).mass_nonneg _)).trans
      (((Q i).mass_lower_le _ _).trans m)) (mul_nonneg d.le gi.nn)) _)
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (P.mass_nonneg _)).trans (P.mass_lower_le _ _))
      (mul_nonneg d.le h.nn))).trans_lt ?_)
  linarith

end OAI.NumberTheory.Langlands.Price
