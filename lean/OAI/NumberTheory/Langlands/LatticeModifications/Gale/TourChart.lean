module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPredict
public import OAI.AlgebraicGeometry.Langlands.Berk.ChartStudy
import OAI.NumberTheory.Langlands.BLine.Limits
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Gale core: two upper estimates

* Changing coefficients on voltages (`MeterAPI`).
* Engine arc PSH limits, locally on charts with admissible study.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Filter Set Real

variable {p : Nat.Primes} {ι : Type} [Fintype ι]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {J : ι → LeafJob S.chassis}

open Rates

private lemma bill_le {w w' x m : Arrays S Z} {η r : ℝ}
    (he : 0 ≤ η) (hw : dist w w' ≤ η) (hx : ∀ i s a, |x i s a| ≤ m i s a * r) :
    |cost w x - cost w' x| ≤ η * (∑ i, ∑ s, ∑ a, m i s a) * r := by
  simp only [cost, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)))
  rw [abs_mul, mul_assoc]
  refine mul_le_mul ?_ (hx i s a) (abs_nonneg _) he
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist ..).trans ((dist_le_pi_dist ..).trans ((dist_le_pi_dist ..).trans hw))

theorem meterAPI : MeterAPI := by
  constructor
  intro F _ _ S p l y Z ε he
  let m : Arrays S Z := fun i s a =>
    ((y i).profile s).size (((y i).arr s).panelEquiv.symm a)
  let M := ∑ i, ∑ s, ∑ a, m i s a
  let η := ε / (|M|+1)
  have hη : 0 < η := div_pos he (by positivity)
  have hM : η * M ≤ ε :=
    (mul_le_mul_of_nonneg_left ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
      hη.le).trans (div_mul_cancel₀ ε (by positivity)).le
  refine ⟨η, hη, fun v w w' hw => ⟨?_, ?_⟩⟩
  · intro P N hp c hc d
    refine (bill_le (m:=m) hη.le hw (fun i s a => ?_)).trans
      (mul_le_mul_of_nonneg_right hM hp)
    exact Step.voltage_le _ _ (((hc i s).face _).clean d).pole hp
  · intro P N r hr c hc X f ξ ha z
    refine (bill_le (m:=m) hη.le hw (fun i s a => ?_)).trans
      (mul_le_mul_of_nonneg_right hM hr)
    let b := ((v.quake i).arr s).panelEquiv.symm a
    obtain ⟨_, _, h⟩ := (ha.slot i s).face b
    obtain ⟨_, _, ht, eq⟩ := h z
    have le := ht.voltage_le hr
    rw [eq, show ((v.quake i).arr s).panelEquiv b = a by exact Equiv.apply_symm_apply ..] at le
    simpa only [Stroke.voltage, add_sub_cancel_left] using le

namespace Engine.Plays

open AlgebraicGeometry.Langlands
open scoped Berk
open _root_.Topology BLine

variable {X : Sheet p}

private lemma reg (c : Berk.Chart (K p) X.A) {V} (hs : V ⊆ c.e.source)
    (b : Ban (K p) X.A) :
    c.study.RegOn V (fun t => Ban.eval (c.point t) b) := by
  apply c.regOn_of_regOn (f := fun z => Ban.eval z b) hs
  intro a _
  refine Berk.RegAt.of_approx fun ε he => ?_
  obtain ⟨n, f, g, h⟩ := Ban.approx b ε he
  exact ⟨g, n, f, fun z => (h z).1, fun z => (h z).2⟩

lemma chart {e : Engine v Z J} {x u} (h : e.Plays X x u)
    (c : Berk.Chart (K p) X.A) (ha : c.study.Admissible)
    (a : BLine (K p)) (hx : a ∈ c.e.source) :
    WPSHAt a (fun t => -e.limVal (x (c.point t)) (fun n => u n (c.point t))) := by
  obtain ⟨L, hL⟩ := h.part (c.e a)
  have hp := (c.tendsto_point hx).eventually hL
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hp
  obtain ⟨V, hsub, ho, hx'⟩ := mem_nhds_iff.mp (inter_mem hU (c.e.open_source.mem_nhds hx))
  have hs : V ⊆ c.e.source := fun _ hy => (hsub hy).2
  have part' : ∀ t, pt t ∈ V → e.part (x (c.point t)) = L :=
    fun _ ht => hu (hsub ht).1
  have hw := h.motion _ ha ho hs c.point (reg c hs) part'
  have hf : ∀ᶠ n in ultra, ∀ z, e.Fits (x z) (u n z) := Ultrafilter.of_le _ h.fits
  refine wpshAt_of_tendsto (F:=ultra) (ho.mem_nhds hx') (hw.filter_mono (Ultrafilter.of_le _))
    ⟨e.bound, ?_⟩ ?_
  · filter_upwards [tendsto_fst.eventually hf,
      (a.tendsto_pt_cn.comp tendsto_snd).eventually (ho.mem_nhds hx')] with ⟨n, t⟩ hf' ht
    have hb := (hf' (c.point t)).bound
    rw [part' t ht] at hb
    rwa [abs_neg]
  intro t ht
  obtain ⟨W, hW, he⟩ := h.uniform L _ (part' t ht)
  have gt := e.tendsto (h.fits.mono fun _ hn => hn (c.point t))
  rw [part' t ht] at gt
  apply (gt.neg.comp tendsto_fst).congr'
  filter_upwards [tendsto_fst.eventually (he.filter_mono (Ultrafilter.of_le _)),
    tendsto_snd.eventually (c.continuousAt_point (hs ht) hW),
    tendsto_snd.eventually (continuous_pt.continuousAt (ho.mem_nhds ht))]
    with ⟨n, t'⟩ hn ht' ht''
  exact congrArg Neg.neg (hn _ ht' (part' t' ht'')).symm

end Engine.Plays

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
