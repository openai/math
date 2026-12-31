module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Zoom

/-!
# Free lenses: the price law

For a customer at a broad aperture, with a bright twin, prices are given
by the gross rate times normalized share. They are monotone by the
pricing route on tiny lit masks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter Mask

lemma lit_nonempty {A : Type*} [GeneralizedBooleanAlgebra A] {μ : A → ℝ}
    (a : Mask.Add μ) {Ω : A} (h : 0 < μ Ω) : (lit μ).NeBot := by
  refine ⟨fun g => ?_⟩
  have t : ∀ᶠ _ in lit μ, False := by rw [g]; exact eventually_bot
  obtain ⟨p, r⟩ := ((eventually_bits Ω).mp
    (eventually_tiny.mp (eventually_lit.mp t) Ω)).exists
  apply h.not_ge
  rw [← a.sum_parts p]
  exact Finset.sum_nonpos fun i hi => le_of_not_gt (r i hi)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}
open Worth Pane

section

/-- Advertised law. -/
structure Menu (e : Eagle s Ω) (paint : Worth.Paint S r) (x : Qty) (j m : ℝ)
    (b : Law) : Prop where
  endpt : b.J = j
  fares (k) : b.B k = m * rate e paint (r.here x) k

variable {x : Qty} {j m : ℝ}

omit [Serre.Available] in
lemma Broad.patch (b : Broad e r paint x j) : Patch e paint (r.here x) j :=
  ⟨here_nn r b.white.nonneg, b.pos, b.wide⟩

/-- Monotonicity via Ride, on lit masks:
compare earnings at k against a lower deadline; vary the lower
positive aperture to compare with i < k (also i=0). -/
lemma Bank.menu [PrintingKit] (B : Bank Q paint) (hue : Hue Q paint)
    (pos : 0 < mass Ω Ω) (b : Broad e r paint x j)
    {a a' : Client M} (z : Kin Q a a' m) (o : obs r a.A = r.here x) :
    ∃ w, Menu e paint x j m w := by
  have v := B.basic.eagle
  have := lit_nonempty (mass_add Ω) pos
  let V := (atTop : Filter ℕ) ×ˢ Mask.lit (mass Ω)
  have ride : Ride Q V Prod.fst Prod.snd (fun _ => a) (r.here x) m :=
    ⟨tendsto_fst, tendsto_snd, .of_forall (fun _ => ⟨a', z⟩),
      tendsto_const_nhds.congr (fun _ => o.symm)⟩
  have c : Continuous (rate e paint (r.here x)) := Patch.cont v
  have zero : m * rate e paint (r.here x) 0 = 0 :=
    mul_eq_zero_of_right _ (gross_zero v hue _)
  refine ⟨⟨j, fun k => m * rate e paint (r.here x) k, b.pos, zero, ?_,
      (continuous_const.mul c).continuousOn⟩, rfl, fun _ => rfl⟩
  intro i hi k hk le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  have kp := hi.1.trans_lt lt
  have pk := (b.lower kp hk.2 v hue).patch
  have lim := B.income ride tendsto_const_nhds e.O.costs.zero_mem zero_lt_one pk
  let f := rate e paint (r.here x)
  have lo : Tendsto (fun l => m * (f l - (l - i))) (𝓝[>] i) (𝓝 (m * f i)) := by
    have t := c.tendsto i
    simpa only [sub_self, sub_zero] using! ((t.sub (tendsto_id.sub_const i)).const_mul m).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi i))
  apply le_of_tendsto lo
  filter_upwards [Ioo_mem_nhdsGT lt] with l hl
  have pl := (b.lower (hi.1.trans_lt hl.1) (hl.2.le.trans hk.2) v hue).patch
  have g := ge_of_tendsto lim (B.down ride pl tendsto_const_nhds kp e.O.costs.zero_mem
    zero_lt_one hl.2 (l - i) (sub_pos.mpr hl.1))
  simpa only [one_mul] using g

end

/-!
# The free view

For a customer with bright twin: the cap is universal (ceiling at a
little larger aperture). Bright customers get attainment from the
short bite test. Transfer to ordinary customers by comparing at deep
coupon endpoints; this uses depth convexity.
-/

open Pillar

variable [PrintingKit]
variable {x : Qty} {j m : ℝ} {a : Client M} {w : Law}

namespace Bank

variable (B : Bank Q paint) (d : Bool)
include B

/-- Fixed-depth clip estimate from ceiling earnings.
Apply ceiling a little to the right to compensate yaw,
then compare via the lens. -/
lemma cap {u : r.F → ℝ} (p : Patch e paint u j) (z : Fly Q a m)
    (o : obs r a.A = u) (K : Mask S) {t} (ht : 0 ≤ t) :
    clip (lens Q a d 0).M ((lens Q a d 0).L K j t) 1 ≤
      mass Ω K * (m * rate e paint u j) := by
  have v := B.basic.eagle
  have c : Continuous (rate e paint u) := Patch.cont v
  have lim : Tendsto (fun k => m * (rate e paint u k + (k - j))) (𝓝 j)
      (𝓝 (m * rate e paint u j)) := by
    simpa only [sub_self, add_zero] using!
      (((c.tendsto j).add (tendsto_id.sub_const j)).const_mul m)
  apply ge_of_tendsto ((lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi j))).const_mul _)
  filter_upwards [self_mem_nhdsWithin, (p.near v).filter_mono nhdsWithin_le_nhds]
    with k hk pk
  obtain ⟨U, hU, h⟩ := B.sky pk (sub_pos.mpr hk)
  obtain ⟨n, g, e1, sm, d1, j1⟩ := (h.and ((B.slot d pk.pos).and
    ((cheap v pk.pos e.O.costs.zero_mem).and
      ((v.air.depth_tendsto.eventually (eventually_ge_atTop t)).and
        ((target_limit k).eventually (le_mem_nhds hk)))))).exists
  refine le_trans ?_ (g K _ _ z (o.symm ▸ mem_of_mem_nhds hU))
  have r := B.reach z d .zero K
  have s1 : Spark (lens Q a d 0).M ((lens Q a d 0).L K j t)
      (clip (lens Q a d 0).M ((lens Q a d 0).L K j t) 1) :=
    ⟨_, zero_lt_one, (one_mul _).le⟩
  rw [← one_mul (clip _ _ 1)]
  apply (coupon_ribbon z.famous (sm K) zero_lt_one).lower
  rw [← free_head z.famous d, e1 K _ _ z]
  exact s1.anti ((r.anti p.pos.le j1 (ht.trans d1)).trans (r.nest p.pos.le ht d1))

variable [LengthComplete (window Q).dial.D]
variable (hue : Hue Q paint) (b : Broad e r paint x j)
variable (menu : Menu e paint x j m w)
include hue b menu

lemma free_fence (z : Fly Q a m) (o : obs r a.A = r.here x) :
    Fenced (lens Q a d 0).M (lens Q a d 0).L (mass Ω) w := by
  apply (B.silver z d .zero).fenced
  intro k ok kp _ ε he t
  have p := (b.lower kp (ok.2.trans menu.endpt.le) B.basic.eagle hue).patch
  rw [menu.fares]
  exact ⟨max t 0, le_max_left .., .of_forall fun K =>
    (B.cap d p z o K (le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (mass_nonneg ..))⟩

lemma bright (z : Fly Q a m) (o : obs r a.A = r.here x) (cell : Cell r a.A) :
    View (lens Q a d 0).M (lens Q a d 0).L (mass Ω) w := by
  apply (B.free_fence d hue b menu z o).of_short
  intro k ok kp t ε ht he
  have p := (b.lower kp (ok.2.trans menu.endpt.le) B.basic.eagle hue).patch
  have hm : 0 < m + 1 := add_pos_of_nonneg_of_pos z.nonneg zero_lt_one
  have hp := div_pos he hm
  obtain ⟨U, hU, h⟩ := B.short p hp d t ht
  filter_upwards [h] with K h
  refine ⟨t, ⟨ht.le, le_rfl⟩, (h _ _ z (o.symm ▸ mem_of_mem_nhds hU) cell).mono ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg ..)
  rw [menu.fares, mul_sub]
  linarith [div_mul_cancel₀ ε hm.ne']

/-- Transfer from bright twin: compare loss scan
exactly on yearly slots at the remote end of the menu. -/
lemma free_view {a'} (z : Kin Q a a' m) (o : obs r a.A = r.here x) :
    View (lens Q a d 0).M (lens Q a d 0).L (mass Ω) w := by
  have g := B.bright d hue b menu z.twin (z.obs_eq.trans o) z.bright
  have f := B.free_fence d hue b menu z.flies o
  have v := B.basic.eagle
  have dep := v.air.depth_tendsto
  have ok : ∀ᶠ n in atTop, w.ok (target n w.J) :=
    .of_forall (target_band w.pos.le)
  refine f.of_remote (fun K => B.convex z.flies d .zero K w) dep
    (target_limit _) ok (fun R => (g.scan_loss R dep _ ok).congr' ?_)
  filter_upwards [(scan_fst ..).eventually
    ((cheap v w.pos e.O.costs.zero_mem).and
      ((B.slot d w.pos).and (B.coupon w.pos)))] with ⟨n, K⟩ h
  obtain ⟨sm, slot, sq⟩ := h
  have p := (z.same _ (sm K) (sq K)).price
  unfold Pane.loss Pane.cost
  exact congrArg (fun c => e.depth n * w.area (target n w.J) - c / mass Ω K)
    (((congrArg₂ gap (free_head z.twin.famous d) (slot K _ _ z.twin).symm).trans p.symm).trans
      (congrArg₂ gap (free_head z.flies.famous d).symm (slot K _ _ z.flies)))

end Bank
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
