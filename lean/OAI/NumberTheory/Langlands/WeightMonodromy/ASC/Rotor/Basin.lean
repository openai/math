module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Pool
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.Tactic.Linarith

/-!
# Diagonal exactness

With age cap a, suppose D is a diagonal of the kind given by
`Pool.basin`. Then D(F) ≤ (B/2) E F², where B is number of labels
times the coefficient. Equality is preserved under meets, joins and
limits from below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {a B : ℝ}
  {D : Score2 L → ℝ} {x y : Score2 L}

open MeasureTheory

/-- Energy is modular. -/
theorem energy_mod (x y : Score2 L) :
    (x ⊔ y).pair (x ⊔ y).toScore + (x ⊓ y).pair (x ⊓ y).toScore =
      x.pair x + y.pair y := by
  have rx := x.realizes_fst y.toScore
  have ry := x.realizes_snd y.toScore
  have rs := rx.sup ry
  have ri := rx.inf ry
  rw [Score2.toScore_sup, Score2.toScore_inf, rs.pair rs, ri.pair ri, rx.pair rx, ry.pair ry]
  have sx := x.l2; have sy := y.l2
  have ss := sx.sup sy; have si := sx.inf sy
  rw [← integral_add (rs.integrable_mul rs ss ss) (ri.integrable_mul ri si si),
    ← integral_add (rx.integrable_mul rx sx sx) (ry.integrable_mul ry sy sy)]
  refine integral_congr_ae (.of_forall fun _ => ?_)
  apply (show ∀ p q : ℝ, max p q * max p q + min p q * min p q = p*p + q*q from by
    intro p q
    rcases le_total p q with h|h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h])

/-- Clipping below a scalar. -/
private theorem energy_clip (x : Score2 L) (s : ℝ) :
    let y := x ⊓ Score2.constant s
    2 * s * (x.mean - y.mean) ≤ x.pair x - y.pair y := by
  let c : Score2 L := Score2.constant s
  let z := x ⊔ c
  have mod := energy_mod x c
  have mean := congrArg (· * s) (Score2.mean_sup_add_mean_inf x c)
  have d := Score.d2_sq z.l2 c.l2
  have pc : z.pair c = z.mean * s := Score.pair_constant _ _
  have cc : c.pair c = c.mean * s := Score.pair_constant _ _
  dsimp only
  linarith only [mod, mean, d, pc, cc, sq_nonneg (z.d2 c)]

namespace Basin

/-- Sweep the clipping threshold in small steps. The cumulative error is
at most B times step times the final mean. -/
private theorem sweep (hD : Basin D a B) {e : ℝ} (he : 0 ≤ e) (n : ℕ)
    (hx : x ∈ Ages L a) (hn : x ≤ .constant (n * e)) :
    D x ≤ B / 2 * x.pair x + B * e * x.mean := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    rw [le_antisymm (show x ≤ 0 from hn) hx.1, hD.zero]
    simp
  | succ n ih =>
    let s := n * e
    let t := min (s + e) a
    let y := x ⊓ Score2.constant s
    have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) he
    have ht : t ∈ Set.Icc 0 a := ⟨le_min (add_nonneg hs he) hD.cap, min_le_right ..⟩
    have hy : y ∈ Ages L a :=
      ⟨le_inf hx.1 (cmono hs), inf_le_left.trans hx.2⟩
    have xt : x ≤ .constant t := by
      unfold t
      rcases min_choice (s + e) a with h|h <;> rw [h]
      · simpa only [s, Nat.cast_succ, add_mul, one_mul] using hn
      · exact hx.2
    have step := hD.step hy hx inf_le_left ht xt
    have mn : 0 ≤ x.mean - y.mean :=
      sub_nonneg.mpr (Score2.strictMono_mean.monotone (show y ≤ x from inf_le_left))
    have st := step.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show t ≤ s + e from min_le_left ..) hD.rate) mn)
    have clip := mul_le_mul_of_nonneg_left (energy_clip x s) hD.rate
    linarith only [st, clip, ih hy inf_le_right]

open Filter Topology

/-- Diagonal upper bound. -/
theorem upper (hD : Basin D a B) (hx : x ∈ Ages L a) :
    D x ≤ B / 2 * x.pair x := by
  let r := B / 2 * x.pair x
  have lim : Tendsto (fun e : ℝ => r + B * e * x.mean) (𝓝[>] 0) (𝓝 r) := by
    have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds (x := r) |>.add ((ht.const_mul B).mul_const x.mean)
  refine ge_of_tendsto lim ?_
  refine (eventually_mem_nhdsWithin).mono ?_
  intro e (he : 0 < e)
  obtain ⟨n, hn⟩ := exists_nat_gt (a / e)
  exact sweep hD he.le n hx (hx.2.trans (cmono ((div_lt_iff₀ he).mp hn).le))

/-- Diagonal lower bound desired; paired with ages hypothesis. -/
def Full (D : Score2 L → ℝ) (a B : ℝ) (x : Score2 L) : Prop :=
  x ∈ Ages L a ∧ B / 2 * x.pair x ≤ D x

theorem lattice (hD : Basin D a B) (hx : Full D a B x) (hy : Full D a B y) :
    Full D a B (x ⊓ y) ∧ Full D a B (x ⊔ y) := by
  have hi : x ⊓ y ∈ Ages L a :=
    ⟨le_inf hx.1.1 hy.1.1, inf_le_left.trans hx.1.2⟩
  have hs : x ⊔ y ∈ Ages L a :=
    ⟨hx.1.1.trans le_sup_left, sup_le hx.1.2 hy.1.2⟩
  have b := hD.blend hx.1 hy.1
  have eq := congrArg (B / 2 * ·) (energy_mod x y)
  refine ⟨⟨hi, ?_⟩, hs, ?_⟩
  · linarith only [eq, b, hD.upper hs, hx.2, hy.2]
  · linarith only [eq, b, hD.upper hi, hx.2, hy.2]

theorem limit (hD : Basin D a B) (hx : x ∈ Ages L a)
    {u : ℕ → Score2 L} (hu : ∀ n, Full D a B (u n)) (ux : ∀ n, u n ≤ x)
    (lim : Tendsto u atTop (𝓝 x)) :
    Full D a B x := by
  have tr (y : Score2 L) : dist y 0 ^ 2 = y.pair y := Score.d2_zero_sq _
  have plim : Tendsto (fun n => (u n).pair (u n)) atTop (𝓝 (x.pair x)) := by
    simpa only [tr] using (lim.dist (tendsto_const_nhds (x := 0))).pow 2
  refine ⟨hx, le_of_tendsto (plim.const_mul _) ?_⟩
  exact .of_forall fun n => (hu n).2.trans (hD.mono (hu n).1 hx (ux n))

end Basin

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
