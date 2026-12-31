module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Pass the pairing estimate to the trials limit

`roll` transports `Press` (for product **stages**) to `Fee`
(for product **messages and marks**). There are two points
deserving care:

* `Press` needs deficit control even at arbitrarily short
  durations *for one fixed stage*. Use the uniform trials
  approximation (the `FiniteAPI`): we get such control
  for an arbitrarily small increase of the row coefficient.
* In the conclusion, `Quote` only needs one background
  number per row (in addition to the extracted output,
  sensors, given digit state, duration and coefficients).
  We get convergence of that number directly by calibration;
  we don't need uniform distance bounds on auxiliary
  factors as we pass to the limit in `Quote`.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

open Langlands

open Langlands.Lab Langlands.EN Compression _root_.Filter Topology

/-- Uniformity in the (short) duration and digit input.
Increase the coefficient `B` by `ε * w`. -/
private lemma trial [FiniteAPI]
    {ι : Type} [Fintype ι]
    {H : Geo finiteKit} {w : ℝ}
    {M : Lab finiteKit} {D : ALab finiteKit}
    {m : Msg ι Unit M} {J : Mark ι Unit D}
    (g : Good H w) (hm : m.Valid) (hv : J.Valid)
    {B a ε : ℝ}
    (bound : ∀ S ∈ Set.Ioc 0 a,
      ∀ z : State H D.lab, Caps D z 0 S → cost m J S z ≤ S * B)
    (he : 0 < ε) :
    ∃ t : Trial ι Unit M,
      t.Good m J ε ∧ t.stage.Full m.σ ∧
      ∀ S ∈ Set.Ioc 0 a,
        ∀ z : State H D.lab, Caps D z 0 S →
          deficit S (t.input m J S z) ≤ S * (B + ε * w) := by
  have laws := FiniteAPI.trials hm hv
  obtain ⟨δ, hd, approx⟩ := laws.uniform he
  obtain ⟨t, ht, full⟩ := laws.full (lt_min he hd)
  refine ⟨t, ht.mono (min_le_left ..), full, ?_⟩
  intro S hS z hz
  calc _ ≤ cost m J S z + ε * S * w := by
          rw [add_comm, ← sub_le_iff_le_add]
          exact (le_abs_self _).trans
            (approx t (ht.mono (min_le_right ..)) g hz).2.2
       _ ≤ S * B + ε * S * w := by gcongr; exact bound _ hS _ hz
       _ = _ := by ring

/-- The pairing assertion is sequentially closed in the coefficients,
background lengths and output jointly. -/
private lemma limit
    {I : Type} [Fintype I] {H : Geo finiteKit}
    {D : I → ALab finiteKit} {M : I → Lab finiteKit}
    {T : ℝ} {x : State H (ALab.fpi D).lab}
    {B ℓ : I → ℝ} {y : State H (.fpi M)}
    {B' ℓ' : ℕ → I → ℝ} {y' : ℕ → State H (.fpi M)}
    (q : ∀ n, Quote D M T (B' n) (ℓ' n) x (y' n))
    (hb : ∀ i, Tendsto (fun n => B' n i) atTop (𝓝 (B i)))
    (hl : ∀ i, Tendsto (fun n => ℓ' n i) atTop (𝓝 (ℓ i)))
    (hy : Tendsto y' atTop (𝓝 y)) :
    Quote D M T B ℓ x y := by
  unfold Quote
  intro e h hh p d
  have he : Tendsto (fun n => √(T ^ 2 * ∑ i, B' n i)) atTop (𝓝 (√e)) :=
    (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun i _ => hb i))).sqrt
  have hsum : Tendsto (fun n => ∑ i, h i * ℓ' n i) atTop (𝓝 (∑ i, h i * ℓ i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hl i)
  exact le_of_tendsto_of_tendsto'
    (((hy.pairing tendsto_const_nhds).sub tendsto_const_nhds).sub hsum).abs
    ((tendsto_const_nhds.mul he).mul (((hy.dist tendsto_const_nhds).add tendsto_const_nhds).add he))
    (fun n => q n h hh)

/-- From product stages to real compression. -/
public theorem roll [FiniteAPI] [ThermalAPI] [RealAPI] [ReadAPI]
    (press : Press) : Fee := by
  intro I ι _ _ H w M D m J T B x g hm hv hn hT hb bound hx emit
  obtain ⟨a, ha, bound⟩ := bound

  -- Along each row take trials of increasing accuracy with
  -- full stages and finite-stage short-duration control.
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have elim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t ht full short using fun (n : ℕ) (i : I) =>
    trial g (hm i) (hv i) (fun S h => bound S h i) (he n)
  let B' (n : ℕ) (i : I) := B i + ε n * w
  let ℓ' (n : ℕ) (i : I) :=
    lon ((t n i).input (H := H) (m i) (J i) T 0) - T * rate H (t n i).stage.b.noise.lab
  let y' (n : ℕ) := extract T ((Trial.pi (t n)).input (Msg.pi m) (Mark.pi J) T x)

  apply limit (B' := B') (ℓ' := ℓ') (y' := y')
  · -- Finite-stage pairing on each product trial.
    -- The mark used by that trial is exactly the product of
    -- the marks used by its row trials.
    intro n
    unfold y'
    rw [Trial.input, Trial.mark_pi]
    exact press g
      (fun i => (t n i).msg_valid (hm i)) (fun i => (t n i).mark_valid (hv i)) hn
      (fun i => (ht n i).valid) (full n)
      hT (fun i => add_nonneg (hb i) (mul_nonneg (he n).le g.pos.le))
      ⟨a, ha, fun S hS i => short n i S hS⟩
      hx emit
  · intro i
    simpa only [zero_mul, add_zero] using (elim.mul_const w).const_add (B i)
  · -- Row calibration after subtracting the noise contribution
    -- (we need it only at duration T, not uniformly).
    intro i
    have row : OK w (m i) (J i) T (0 : State H (D i).lab) :=
      ⟨g, hm i, hv i, (caps_zero ..).mono le_rfl hT.le⟩
    have tr : Tendsto (fun n => t n i) atTop (trials (m i) (J i)) :=
      tendsto_trials elim (.of_forall fun n => ht n i)
    simpa only [calLen, lon_zero, add_zero] using! row.tendsto_len.comp tr
  · -- The products approach the same trials filter used
    -- to define compression of the given product data.
    have prod : OK w (Msg.pi m) (Mark.pi J) T x :=
      ⟨g, Msg.Valid.pi hm, Mark.Valid.pi hv, hx⟩
    exact prod.y.converges.comp (tendsto_trials elim
      (.of_forall fun n => Trial.Good.pi (he n).le (ht n)))

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
