module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
import OAI.AlgebraicGeometry.Langlands.Berk.ChartStudy
import OAI.NumberTheory.Langlands.BLine.Limits

/-!
# Curve PSH tests with a limit over grids

A version of `Gale.Engine.Plays.chart`, to reuse with many engines.
A function on the points can be specified by locally constant period
and PSH functions at each fixed period. Uniform bounds and uniformity
at classical points allow taking limit over grids.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open AlgebraicGeometry.Langlands

open Filter Topology Gale BLine
open scoped Berk

variable {p : Nat.Primes} {X : Sheet p} {P : Type}

structure Sheaf (X : Sheet p) (part : X.Pt → P)
    (f : P → ℕ → X.Pt → ℝ) : Prop where
  period (a : Berk X.A) : ∃ L, ∀ᶠ z in a.cn (K p), part z = L
  bound : ∃ M, ∀ᶠ n in atTop, ∀ z, |f (part z) n z| ≤ M
  uniform (L) (z : X.Pt) (hz : part z = L) :
    ∀ᶠ (w : ℕ × X.Pt) in atTop ×ˢ 𝓝 z, part w.2 = L → f L w.1 w.2 = f L w.1 z
  motion (s : Study (K p)) : s.Admissible →
    ∀ {V : Set (BLine (K p))}, IsOpen V → V ⊆ s.region → ∀ pull : K p → X.Pt,
    (∀ b : Ban (K p) X.A, s.RegOn V (fun t => Ban.eval (pull t) b)) →
    ∀ L, (∀ t, pt t ∈ V → part (pull t) = L) →
    ∀ᶠ n in atTop, WPSHOn V (fun t => -f L n (pull t))

abbrev ultra : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

abbrev limit (f : ℕ → ℝ) : ℝ := limUnder ultra f

lemma tends {f : ℕ → ℝ} {M : ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ M) :
    Tendsto f ultra (𝓝 (limit f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨_, _, hz⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map f)
    (le_principal_iff.mpr (Ultrafilter.of_le atTop (h.mono fun _ hn => abs_le.mp hn)))
  exact ⟨_, hz⟩

variable {part : X.Pt → P} {f : P → ℕ → X.Pt → ℝ}

namespace Sheaf

private lemma reg (c : Berk.Chart (K p) X.A) {V} (hs : V ⊆ c.e.source)
    (b : Ban (K p) X.A) :
    c.study.RegOn V (fun t => Ban.eval (c.point t) b) := by
  apply c.regOn_of_regOn (f := fun z => Ban.eval z b) hs
  intro a _
  refine Berk.RegAt.of_approx fun ε he => ?_
  obtain ⟨n, g, q, h⟩ := Ban.approx b ε he
  exact ⟨q, n, g, fun z => (h z).1, fun z => (h z).2⟩

private lemma chart (h : Sheaf X part f)
    (c : Berk.Chart (K p) X.A) (ha : c.study.Admissible)
    (a : BLine (K p)) (hx : a ∈ c.e.source) :
    WPSHAt a (fun t => - limit (fun n => f (part (c.point t)) n (c.point t))) := by
  obtain ⟨L, hL⟩ := h.period (c.e a)
  have hp := (c.tendsto_point hx).eventually hL
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hp
  obtain ⟨V, hsub, ho, hx'⟩ := mem_nhds_iff.mp (inter_mem hU (c.e.open_source.mem_nhds hx))
  have hs : V ⊆ c.e.source := fun _ hy => (hsub hy).2
  have part' : ∀ t, pt t ∈ V → part (c.point t) = L := fun _ ht => hu (hsub ht).1
  have hw := h.motion _ ha ho hs c.point (reg c hs) L part'
  obtain ⟨M, hm⟩ := h.bound
  refine wpshAt_of_tendsto (F:=ultra) (ho.mem_nhds hx') (hw.filter_mono (Ultrafilter.of_le _))
    ⟨M, ?_⟩ ?_
  · filter_upwards [tendsto_fst.eventually (hm.filter_mono (Ultrafilter.of_le _)),
      (a.tendsto_pt_cn.comp tendsto_snd).eventually (ho.mem_nhds hx')] with ⟨n, t⟩ hf ht
    rw [abs_neg, ← part' t ht]; exact hf _
  intro t ht
  apply ((tends (hm.mono fun _ hn => hn (c.point t))).neg.comp tendsto_fst).congr'
  have gt : Tendsto (fun x : ℕ × K p => (x.1, c.point x.2))
      (ultra ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 (c.point t)) :=
    tendsto_fst.mono_right (Ultrafilter.of_le _) |>.prodMk
      ((c.continuousAt_point (hs ht)).tendsto.comp tendsto_snd)
  filter_upwards [gt.eventually (h.uniform L _ (part' t ht)),
    tendsto_snd.eventually (continuous_pt.continuousAt (ho.mem_nhds ht))]
    with ⟨n, t'⟩ hn ht'
  change -f (part (c.point t)) n (c.point t) = _
  rw [part' t ht]
  exact congrArg Neg.neg (hn (part' t' ht')).symm

theorem aw [Berk.Curves (K p)] (h : Sheaf X part f) (g : ℕ → X.Pt → ℝ)
    {ε : ℝ} (close : ∀ z, ∀ᶠ n in atTop, |g n z - f (part z) n z| ≤ ε)
    {u : X.Pt → ℝ} (tends_to : ∀ z, Tendsto (fun n => g n z) ultra (𝓝 (u z))) :
    X.AW ε u := by
  refine ⟨fun z => limit (fun n => f (part z) n z), fun hc z hz => ?_, fun z => ?_⟩
  · obtain ⟨c, ht, ha⟩ := Berk.Curves.chart hc hz
    exact ⟨c, ht, h.chart c ha _ (c.e.map_target ht)⟩
  · obtain ⟨M, hm⟩ := h.bound
    exact le_of_tendsto ((tends_to z).sub (tends (hm.mono fun _ hb => hb z))).abs
      (Ultrafilter.of_le _ (close z))

end Sheaf
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
