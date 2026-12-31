module

public import OAI.NumberTheory.Langlands.Noise.Channel
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.Noise.Channel.Approx
import OAI.NumberTheory.Langlands.Noise.Channel.Q
import OAI.NumberTheory.Langlands.Noise.Maximal
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.FinLaw.Stability

/-!
# Extension to real channels

1. Compare rational channel states via *arbitrary* couplings, by approximating
   the coupling.
2. Maximal coupling and Fano give a TV modulus.
3. Approximate channels, extend and prove laws.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open Langlands

open Langlands.EN Langlands.Lab Langlands.FinLaw _root_.Filter Topology

variable {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]

omit [Nonempty β] [Nonempty γ] in
private lemma continuous_cost (w : ℝ) :
    Continuous (fun q : FinLaw (β × γ) => cost w q) := by
  exact ((continuous_condEntropy ..).const_mul w).sqrt.add
    ((continuous_condEntropy ..).const_mul w).sqrt

open Real in
private lemma bin_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : binEntropy t ≤ 4 * √t := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h := negMulLog_mul (√t) (√t)
  rw [mul_self_sqrt ht] at h
  rw [h]
  nlinarith [negMulLog_le_one_sub_self (sub_nonneg.mpr ht'), sq_sqrt ht, sqrt_nonneg t,
    mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self (sqrt_nonneg t)) (sqrt_nonneg t)]

omit [Nonempty β] in
private lemma fano {Ω : Type} (p : FinLaw Ω) (X Y : Ω → β) :
    let t := p.prob {x | X x ≠ Y x}
    p.condEntropy X Y ≤ 4 * √t + t * Real.log (Nat.card β) := by
  exact (p.fano X Y id).trans (add_le_add
    (bin_le (prob_nonneg ..) (prob_le_one ..)) le_rfl)

private def modulus (w : ℝ) (C D : Channel α β) : ℝ :=
  2 * √(w * (4 * √(C.tv D) + C.tv D * Real.log (Nat.card β)))

private lemma modulus_self (w : ℝ) (C : Channel α β) : modulus w C C = 0 := by
  simp [modulus, tv_self]

private lemma tendsto_modulus (w : ℝ) {ι : Type*} {l : Filter ι}
    {f g : ι → Channel α β} {C D : Channel α β}
    (hf : Tendsto f l (𝓝 C)) (hg : Tendsto g l (𝓝 D)) :
    Tendsto (fun i => modulus w (f i) (g i)) l (𝓝 (modulus w C D)) :=
  let h := tendsto_tv hf hg
  (((h.sqrt.const_mul 4).add (h.mul_const _)).const_mul w).sqrt.const_mul 2

private lemma exists_coupling {w : ℝ} (hw : 0 ≤ w) (C D : Channel α β) :
    ∃ c : Coupling C D, cost w c.out ≤ modulus w C D := by
  choose r h1 h2 ht using fun x => maximalCoupling (C x) (D x)
  let c : Coupling C D := ⟨r,h1,h2⟩
  have t : c.out.prob {z | z.1 ≠ z.2} = C.tv D := by
    rw [Coupling.out, prob_bind]
    exact expect_congr _ fun x _ => ht x
  have f := fano c.out Prod.fst Prod.snd
  have g := fano c.out Prod.snd Prod.fst
  dsimp only at f g
  rw [t] at f
  rw [show {z : β × β | z.2 ≠ z.1} = {z | z.1 ≠ z.2} by ext; exact ne_comm, t] at g
  refine ⟨c, ?_⟩
  rw [cost, modulus, two_mul]
  exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left f hw))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left g hw))

private def seq (G : Geo finiteKit) (C : Channel α β) (n : ℕ) : State G (ofFinite α) :=
  rational G (C.snap n)

private lemma tendsto_fixed (G : Geo finiteKit) {C : Channel α β} (hc : C.IsRat) :
    Tendsto (seq G C) atTop (𝓝 (rational G C)) := by
  unfold seq
  simp only [snap_fixed hc]
  exact tendsto_const_nhds

variable [ReadingComparisonResults] {G : Geo finiteKit} (hG : Physical G) {w : ℝ}

include hG

private lemma comparison (h : HasRate G w)
    {C : Channel α β} {D : Channel α γ} (c : Coupling C D)
    {x y} (hx : Tendsto (seq G C) atTop (𝓝 x)) (hy : Tendsto (seq G D) atTop (𝓝 y)) :
    dist x y ≤ cost w c.out := by
  have t := ((continuous_cost w).tendsto c.out).comp (Snap.law_tendsto c.out)
  refine le_of_tendsto_of_tendsto (hx.dist hy) t ?_
  filter_upwards [snap_coupling c] with n hn
  obtain ⟨d, hd, he⟩ := hn
  rw [Function.comp_apply, ← he]
  exact rational_coupling hG h d hd

private lemma modulus_bound (h : HasRate G w)
    {C D : Channel α β}
    {x y} (hx : Tendsto (seq G C) atTop (𝓝 x)) (hy : Tendsto (seq G D) atTop (𝓝 y)) :
    dist x y ≤ modulus w C D := by
  obtain ⟨c,hc⟩ := exists_coupling h.nonneg C D
  exact (comparison hG h c hx hy).trans hc

private def real (G : Geo finiteKit) : Family G :=
  fun C => limUnder atTop (seq G C)

private lemma converges (C : Channel α β) :
    Tendsto (seq G C) atTop (𝓝 (real G C)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  obtain ⟨w,h⟩ := hG.hasRate
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have t := tendsto_modulus w (C.snap_tendsto.comp tendsto_fst)
    (C.snap_tendsto.comp tendsto_snd)
  rw [modulus_self] at t
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => modulus_bound hG h
    (tendsto_fixed G (C.snap_rat p.1)) (tendsto_fixed G (C.snap_rat p.2))) t

private lemma real_rat {C : Channel α β} (hc : C.IsRat) : real G C = rational G C :=
  tendsto_nhds_unique (converges hG C) (tendsto_fixed G hc)

private lemma continuous_real : Continuous fun C : Channel α β => real G C := by
  obtain ⟨w,h⟩ := hG.hasRate
  refine continuous_iff_continuousAt.mpr fun C => tendsto_iff_dist_tendsto_zero.mpr ?_
  have t := tendsto_modulus w tendsto_id (tendsto_const_nhds (x := C) (f := 𝓝 C))
  rw [modulus_self] at t
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun D => modulus_bound hG h (converges hG D) (converges hG C)) t

private lemma tendsto_real {f : ℕ → Channel α β} {C}
    (hf : Tendsto f atTop (𝓝 C)) (h : ∀ n, (f n).IsRat) :
    Tendsto (fun n => rational G (f n)) atTop (𝓝 (real G C)) :=
  (((continuous_real hG).tendsto C).comp hf).congr fun n => real_rat hG (h n)

private lemma real_laws : Laws G (real G) where
  relabel C e f := by
    apply tendsto_nhds_unique
        (tendsto_real hG (tendsto_relabel C.snap_tendsto e f) (fun n => (C.snap_rat n).relabel e f))
    refine (((isometry_push _).continuous.tendsto _).comp (converges hG C)).congr fun n => ?_
    exact (rational_relabel hG _ (C.snap_rat n) e f).symm
  prod C D := by
    apply tendsto_nhds_unique
        (tendsto_real hG (tendsto_prod C.snap_tendsto D.snap_tendsto)
          (fun n => (C.snap_rat n).prod (D.snap_rat n)))
    exact ((converges hG C).tens (converges hG D)).congr
      fun n => (rational_prod hG _ _ (C.snap_rat n) (D.snap_rat n)).symm
  det p := (real_rat hG (isRat_det p)).trans (rational_det hG p)
  stable hz C := (hz.closed _).mem_of_tendsto (converges hG C)
    (Eventually.of_forall fun n => (C.snap_rat n).stable hG hz)
  dist_zero C := le_of_tendsto ((converges hG C).dist tendsto_const_nhds)
    (Eventually.of_forall fun n => (C.snap_rat n).dist_zero hG)
  continuous := continuous_real hG
  coupling h _ _ c := comparison hG h c (converges hG _) (converges hG _)
  tv h C D := modulus_bound hG h (converges hG C) (converges hG D)

end OAI.NumberTheory.Langlands.Noise.Channel

namespace OAI.NumberTheory.Langlands.Noise

/-- Channel theorem, given the reading distance bound. -/
public theorem channels_of_reading [EN.ReadingComparisonResults] : Channels where
  laws hG := Classical.epsilon_spec (p := Channel.Laws _) ⟨_, Channel.real_laws hG⟩

end OAI.NumberTheory.Langlands.Noise
