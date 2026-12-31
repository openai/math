module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Moon
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor

/-!
# Warranty to burst
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Mandate Filter _root_.Topology

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I}
  {P : Site l y} {j : Jubilee P} {r : Cab M P} {a : Staff M}

private lemma bid (hp : P.Good) {d : Iris.Dealer S} (hc : d.Coverage)
    {u} (hu : S.clock.Bold p P.s.q.shape.order u) :
    ∃ b : Iris.Bid, b.Good ∧ d.wins p P.s.q.shape u P.s.w b := by
  classical
  have := hp.panels
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ P.s.w Finset.univ_nonempty
  let V q := if q = P.s.q.shape then {u} else (∅ : Set _)
  obtain ⟨b, hb, hw⟩ := hc p V _ (hp.sane.native.pos i)
    (by intro q; unfold V; split <;> simp)
    (by
      intro q v hv
      by_cases he : q = P.s.q.shape
      · subst q
        simp [V] at hv
        exact hv.symm ▸ hu
      · simp [V,he] at hv)
  exact ⟨b, hb, hw _ _ (by simp [V]) _ (fun k => lo k (Finset.mem_univ _))⟩

variable {d : Iris.Dealer S}

lemma call (hp : P.Good) (hc : d.Coverage) (h : j.L.Weak)
    (paint : P.t.sched.paint P.X j.L.wx = P.t.sched.paint P.Y j.L.wy) :
    ∃ b, Iris.CallSign P d b (P.X.extend j.L.hx) (P.Y.extend j.L.hy)
      (P.t.sched.paint P.X j.L.wx) := by
  have pos : 0 < j.L.wx := by
    refine lt_of_le_not_ge (fun i => Rat.cast_nonneg.mpr (h.nn_x _)) ?_
    exact fun k => not_le.mpr (h.left_pos hp) (k P.i)
  obtain ⟨b,hb,win⟩ := bid hp hc (Head.brackets hp P.left _ pos)
  refine ⟨b, h.white_x hp, h.white_y hp, ?_, ?_, hb, win⟩
  · simp
  · rw [paint]
    simp

private lemma color (q : ℚ) :
    (fun t k => (j.envelope r a.z).plate t k q 0) =
      Iris.glow j.scope j.e r.Z r.year r.W q := by
  funext t k lo
  unfold Jubilee.envelope Ministry.Floor.envelope
  dsimp only
  rw [map_zero, map_zero, map_zero]
  have e : ((j.Q r).label (v := j.arena r a.z) 0 lo) = (fun _ => if lo then r.W else 0) := by
    cases lo
    · rfl
    · funext i
      exact zero_add _
  rw [e]
  rfl

lemma bursts (hp : P.Good) (hc : d.Coverage) (w : Iris.Warranty d r j.e)
    (h : j.L.Weak)
    (paint : P.t.sched.paint P.X j.L.wx = P.t.sched.paint P.Y j.L.wy)
    (q : Award (j.port r a) (j.starboard r a))
    (dim : q.K.d = S.clock.totalDim)
    (amt : q.amount = S.clock.kappa 0 P.s.w * Worth.mass j.Ω j.Ω) :
    ∀ᶠ L in atTop, ∀ z : ℚ, 0 < z →
      Burst (j.port r a) (j.starboard r a) (j.envelope r a.z) (rate q) L z := by
  obtain ⟨b,bid⟩ := call hp hc h paint
  obtain ⟨g,hg⟩ := hp.exists_clear
  have ev (c : ℝ) : ∀ᶠ L : ℚ in atTop, c ≤ L := by
    obtain ⟨b,t⟩ := exists_rat_gt c
    exact (eventually_ge_atTop b).mono fun _ e => t.le.trans (Rat.cast_le.mpr e)
  filter_upwards [ev b.k, ev (2*g / j.L.wx P.i), ev (g / j.L.wy P.j)] with L hb hx hy
  intro z hz
  have lit := w.lift bid hg hb (by
    rw [Face.extend_val]; exact (div_le_iff₀ (h.left_pos hp)).mp hx) (by
    rw [Face.extend_val]; exact (div_le_iff₀ (h.right_pos hp)).mp hy) j.scope z hz
  rw [← hp.left, ← hp.right] at lit
  rw [Burst, color, rate, amt, dim]
  intro c v
  apply lit
  exact {
    finalMark := ⟨v.finalMark.toFinalMarker,v.finalMark.gate⟩
    early := ⟨v.early.valid,v.early.gate,v.early.spare⟩
    increment := ⟨v.increment.white,v.increment.usage,v.increment.approaches⟩
    plain := v.plain
    satellite := ⟨v.satellite.white,v.satellite.usage,v.satellite.approaches⟩
    inc_before := v.inc_before
    sat_before := v.sat_before }

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
