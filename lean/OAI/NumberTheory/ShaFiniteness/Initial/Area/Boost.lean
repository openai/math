module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Trial
public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Coupon
public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Gain

/-!
# Boosting price on sections vanishing on the test slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

namespace Trial
open WC Stage.Obj

variable (T : Trial S)

/-- Our auxiliary-slot limit at fixed W. -/
abbrev low (W) := needle T.showData.all W

lemma avoids (W) : ∀ᶠ s in T.low W,
    T.B.At (fun v => v.1 ∉ catches T.test.val s.val) := by
  generalize T.B = B
  induction B with
  | nil => simp
  | cons m _ ih =>
    filter_upwards [ih, needle_escape T.test.val T.showData.all W m.v.1] with s hs hm using hs.cons hm

lemma hot_kill (w : ℝ) (u : FinPlace D.K) {x}
    (h : x ∈ (S.V w).red u (T.zeroes w)) :
    S.hotEval u T.test w x = 0 := by
  have e := (S.ev_spec T.test w u).carries
    (((S.ev T.test w).gc _ ⊥).mpr (T.zeroes_le_ker w)) h
  rw [Bundle.red_bot] at e
  exact e

/-- Depth gain on the uncharged evaluation at caught primes. -/
lemma hot_gain {w} (hw : 0 ≤ w) (s : S.menu) (ht : s.val.t ≤ T.test.val.t)
    (u : FinPlace D.K) (hu : u.1 ∈ catches T.test.val s.val)
    {x} (hx : x ∈ (S.V w).base u) (h : x ∈ (S.V w).red u (T.zeroes w)) :
    S.hotEval u s w x ∈ ((S.slot s).base u).down (depth T.test.val s.val u.1) := by
  obtain ⟨ha,hb⟩ := caught T.test.val hu
  exact T.showData.lens u T.test s ha hb ht hw x hx (T.hot_kill w u h)

abbrev sourceDebt (w) := -(S.V w).price (T.zeroes w)

theorem quote_zeroes (W) {w} (hw : 0 ≤ w) :
    ∀ᶠ s in T.low W, (T.charged s w).Quote ((S.ev s w).map (T.zeroes w))
      (coupon T.test.val s.val) (T.sourceDebt w) := by
  filter_upwards [T.avoids W, (needle_t T.showData.all W).eventually
    (ge_mem_nhds T.test.val.t_pos)] with s avoids ht
  have hi := T.ready.integral_restrict s w (T.zeroes_good w) (T.zeroes_le_sol w)
  have hq := (Bundle.quote_top_sub (T.zeroes_good w) _ _).mpr ((S.neutral w).quote_err (T.zeroes_good w))
  have k := hq.gain_primes hi (catches T.test.val s.val) (depth T.test.val s.val)
  rw [Hom.comp_map, zero_add] at k
  simp only [Hom.map_top,Cut.range_incl] at k
  apply k
  intro u hu
  have hb : (S.chargedWith T.view T.B s w).base u = (S.slot s).base u :=
    S.adjust_eq T.view T.B s u (avoids.imp (fun _ hn he => hn (he.symm ▸ hu))) _
  rw [hb]
  change (((S.V w).sub _ _).hot ((S.slot s).can w) _ _).Sends _ _
  rw [((S.ev_spec s w u).comp ((S.V w).spec_incl _ _ u)).hot]
  intro x hx
  exact T.hot_gain hw s ht u hu hx x.property

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
