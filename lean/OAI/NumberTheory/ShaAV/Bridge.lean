module

public import OAI.NumberTheory.ShaAV.NoSimpleBad
public import OAI.NumberTheory.ShaAV.Seed.Request
public import OAI.NumberTheory.ShaAV.MX.Theory
public import OAI.NumberTheory.ShaAV.Torus.API
import OAI.NumberTheory.ShaAV.Bridge.Contradiction
import OAI.NumberTheory.ShaAV.Metric.Height
import OAI.NumberTheory.ShaAV.Metric.Inertia
import OAI.NumberTheory.ShaAV.Twist.Grid
import OAI.NumberTheory.ShaFiniteness.Pad.Global


public section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness Filter

attribute [local instance] pads

private lemma facts [MetricKit] (X : AV) [X.Standard] [X.Algebraic] : Facts X where
  move e e' _ hg h x y := by
    rw [hg.chord_act]
    have hx (z : X) : X.Rat ⊤ z := fun _ => trivial
    exact (hx x).chord_eq (hx y) (fun z _ => h z)
  inertia e _ _ hx hg hi :=
    (hx.mono (alg_le_padAlg e)).chord_inertia hg.toStable hi
  zero := X.height_zero
  act hg hx := hg.height_act hx
  sub := X.height_sub_le
  tors n hx hy hn e := X.height_add_tors hx hy
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, e⟩)
  zsmul c _ hx := X.height_zsmul c hx
  sum h := by simpa using X.height_sum_le (s := Finset.univ) (fun i _ => h i)

private lemma hard {X : AV} {F : Amb} {d : X.Defined F}
    (T : Twist (X.auto d)) : HardScaled T T.period := by
  intro a ha
  apply (T.scale a).hard
  have pos := Int.natAbs_pos.mpr ha
  rw [div_le_iff₀' (by positivity)]
  exact_mod_cast T.period_le_scale ha

instance noSimpleBad [MetricKit] [TorusKit] [ArchTorusKit]
    [Approximation] [MX.Theory] [ArenaTheory] : NoSimpleBad where
  ok X _ _ F _ d u := by
    have : X.Algebraic := d.algebraic
    obtain ⟨L, _, le, h⟩ := bounded d (facts X)
    obtain ⟨N, h⟩ := eventually_atTop.1 h
    have u' : (X.auto (d.mono le)).Unbounded := u.extend le
    obtain ⟨T, ht⟩ := u' N
    obtain ⟨U, eq, k⟩ := T.exists_normalized (X.auto_regular _)
    exact h U.period (eq.symm ▸ ht) U k (hard U)

end SAV.Bridge
