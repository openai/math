module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Run.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Leg.Boot
public import OAI.NumberTheory.Langlands.Probe.Slippage
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.Probe.Funding

/-!
# Mild outward ramp

Move sufficiently slowly for the phase displacement.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open _root_.CategoryTheory DG Filter Topology Probe

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {m : ℤ} {r : Run ι m} {ζ : ι → ℂ}

@[expose] def speed (d : ι → ℕ) (ζ : ι → ℂ) : ℝ :=
  ∑ i, Price.brody (dim d) / (ζ i).im

@[expose] def Mild (r : Ramp ι) (d : ι → ℕ) (ζ : ι → ℂ) : Prop :=
  speed d ζ * r.slope ≤ 1

lemma mild_exists {a b : ι → ℚ} (gap : ∀ i, a i < b i) :
    ∃ r : Ramp ι, (∀ i, a i < r.floor i) ∧ (∀ i, r.ceiling i < b i) ∧ Mild r d ζ := by
  have h : ∀ᶠ x : ℚ in 𝓝[>] 0, speed d ζ * x ≤ 1 := by
    have t := (show Continuous (fun x : ℚ => speed d ζ * x) by fun_prop).continuousAt
      (x := 0)
    exact (t.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by simp))
  have k : ∀ᶠ x : ℚ in 𝓝[>] 0, ∀ i, a i + x + 3 * x < b i := by
    rw [eventually_all]
    intro i
    exact ((show Continuous (fun x => a i + x + 3 * x) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using gap i))
  obtain ⟨x,(hx : 0 < x),hx',hx''⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℚ))) (h.and k)).exists
  exact ⟨⟨fun i => a i + x, x,hx⟩, fun _ => lt_add_of_pos_right _ hx, hx'', hx'⟩

lemma Mild.movement (h : Mild r.toRamp d ζ) (n : ℕ) :
    motion d (slide ζ (real (r.center n))) (slide ζ (real (r.center (n+1)))) ≤
      r.θ n - r.θ (n+1) := by
  let ε := r.θ n - r.θ (n+1)
  have en : 0 ≤ ε := sub_nonneg.mpr (r.θ_anti (Nat.lt_succ_self n)).le
  have en' : 0 ≤ r.slope * ε := mul_nonneg (by exact_mod_cast r.up.le) en
  suffices motion d _ _ = speed d ζ * r.slope * ε from
    this.trans_le (mul_le_of_le_one_left en h)
  rw [speed, mul_assoc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [slide_im, slide_im, min_self]
  have wi : real (r.center (n+1)) i - real (r.center n) i = r.slope * ε := by
    unfold real ε Run.θ
    rw [← r.center_gap n (n+1)]
    push_cast
    ring
  rw [slide, slide, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, wi, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg en']
  ring

variable [PricingAPI]
variable {A : DGCat.{0}} [Stable A] (Q : {q : Price A.triCat // q.Complete})

lemma Mild.expanding [Price.Brody] (h : Mild r.toRamp d ζ) (hz : ζ ∈ upper) :
    Leg.Expanding (fun n => (price d Q (slide ζ (real (r.center n)))).toCuts) r.θ := by
  intro n X high
  have both (m) := slide_upper hz (real (r.center m))
  have lc := (model d Q).close (both n) (both (n+1))
  exact (price d Q _).high_mono (lc.disp.high high) (by linarith [h.movement n])

lemma choose_mild [FundingAPI]
    {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
    {Ω : D.triCat ⥤ (Probe.cat ℚ d A).triCat}
    (u : P.Display (price d Q ζ) Ω) (hq : Q.val.IsIntegral)
    (hp : P.Regular) (hz : ζ ∈ upper) {p : ℝ} (X : Diag seq D)
    {a b : ι → ℚ} (gap : ∀ i, a i < b i)
    (payment : -m - 1 < p - right d ζ (real a)) :
    ∃ r : Run ι m, r.p = p ∧ (∀ i, a i < r.floor i) ∧ (∀ i, r.ceiling i < b i) ∧
      r.Ticket d P X ∧ Mild r.toRamp d ζ ∧
      Sound r P Q.val (price d Q ζ) Ω := by
  obtain ⟨r,lo,hi,s⟩ := mild_exists (d := d) (ζ := ζ) gap
  let C := max ‖real a‖ ‖real b‖
  let K := (gauge d).range ζ C
  obtain ⟨q,t⟩ := Run.plan d P hp r m p K X.ob
  have paid := funded d Q hz
  refine ⟨⟨q,r,p,K⟩, rfl, lo, hi, t, s, u, hq, eval_exact _ _ _, ?_, ?_,
    ⟨_,_,paid⟩⟩
  · intro x l h X
    refine paid.range hz (fun i => ?_) X
    have l' : real a i ≤ real x i := Rat.cast_le.mpr ((lo i).le.trans (l i))
    have h' : real x i ≤ real b i := Rat.cast_le.mpr ((h i).trans (hi i).le)
    have na : |real a i| ≤ C := (norm_le_pi_norm (real a) i).trans (le_max_left ..)
    have nb : |real b i| ≤ C := (norm_le_pi_norm (real b) i).trans (le_max_right ..)
    exact abs_le.mpr ⟨(abs_le.mp na).1.trans l', h'.trans (abs_le.mp nb).2⟩
  · intro x l h X high
    have low : real a ≤ real x :=
      fun i => Rat.cast_le.mpr ((lo i).le.trans (l i))
    exact (model d Q).eval_ge hz x ((price d Q ζ).high_ge high)
      (payment.trans_le (sub_le_sub_left (right_anti d hz low) _))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
