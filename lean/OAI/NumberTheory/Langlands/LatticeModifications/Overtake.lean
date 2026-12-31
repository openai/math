module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Subsidy
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom
import OAI.Combinatorics.Langlands.GapSup

/-!
# Rescaling the point assay

Speed restrictions compete with the yaw aperture in how deep a point
assay one can demand. The *same* Era criterion as for monotonicity in
yaw also measures offers across different speeds: through the passage
to the horizontal coupon.

`KH.Permit.overtake`: overtake a coupon by raising yaw. The extra yaw
pays for any speed increases up to a relative bound. Need morning
conditions on the fleck being overtaken and wax readings (both coupons).

`KH.request_speed`: finitely many widths, prepare an overtaker with
rational speeds. And soak goes back to slower speeds,
`Fleck.soaked_of_driven`.

This is to make a horizontal limit argument with rational speeds
**on the same stay**, not just to compare resulting numerical prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology
open scoped Ac

section
variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {U : UFrame I}

/-- Increased yaw buys back lease displacement depth in exact proportion. -/
private theorem Lease.backscale {c : Capsule C sites} {L L' : Lease c}
    {y y' : ℝ} (hy : 0 < y) (le : y ≤ y')
    (area : ∀ i ⦃d d'⦄, 0 < d → d' ≤ d → y' * d' = y * d → L.area i d ⊆ L'.area i d')
    {K} (s : L'.job.Strong U y' K) :
    L.job.Strong U y K := by
  have hy' := hy.trans_le le
  have top : Tendsto (fun d => y * d / y') atTop atTop :=
    (tendsto_id.const_mul_atTop hy).atTop_div_const hy'
  intro ε hε
  filter_upwards [s ε hε] with i si
  filter_upwards [top.eventually si, eventually_gt_atTop (0 : ℝ)] with d sd hd
  have dle : y * d / y' ≤ d :=
    (div_le_iff₀' hy').mpr (mul_le_mul_of_nonneg_right le hd.le)
  have eqn : y' * (y * d / y') = y * d := mul_div_cancel₀ _ hy'.ne'
  intro x hx
  rw [← eqn]
  exact (sd x (Set.image_mono (area i hd dle eqn) hx)).trans
    (mul_le_mul_of_nonneg_left dle (mul_pos hε (c.mass_pos i)).le)
end

open Supply PIT

/-- Overtakers with rational speeds, given finitely many widths and a small yaw premium. -/
lemma KH.request_speed {L : Type} [Fintype L] {c : ClockData L}
    {p : ℕ} {o : List L} {w : c.Panel → ℝ} (h : c.Native p o w)
    (g : Face) (a : ℚ) (X : Finset Qty) {δ : ℚ} (hδ : 0 < δ) :
    ∃ w', c.Native p o w' ∧ (∀ i, ∃ q : ℚ, (q : ℝ) = w' i) ∧ w ≤ w' ∧
      ∀ x ∈ X, ∀ z, XP.Live g a x z →
        ∀ i, (z : ℝ) * w' i ≤ ((z + δ : ℚ) : ℝ) * w i := by
  have room : ∀ᶠ v in 𝓝 w, ∀ x : X, ∀ i, (XP.cap g a x : ℝ) * (v i - w i) < δ * w i := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun i => ?_
    apply (isOpen_lt (continuous_const.mul ((continuous_apply i).sub continuous_const))
      continuous_const).mem_nhds
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, Pi.sub_apply, sub_self, mul_zero]
    exact mul_pos (Rat.cast_pos.mpr hδ) (h.pos i)
  obtain ⟨y, limit, lt, rat⟩ := rat_descenders w
  obtain ⟨n, ok, cost⟩ := (limit.eventually (h.has_room.and room)).exists
  refine ⟨y n, ok, rat n, fun i => (lt n i).le, ?_⟩
  intro x hx z live i
  rw [Rat.cast_add, add_mul, ← sub_le_iff_le_add', ← mul_sub]
  exact (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr live.le)
    (sub_nonneg.mpr (lt n i).le)).trans (cost ⟨x, hx⟩ i).le

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {j : ℕ} {w : S.clock.Panel → ℝ}

namespace Fleck

variable {v : I → Venue l y} (φ : Fleck v j)

/-- Change just the speeds. -/
abbrev driven (w : S.clock.Panel → ℝ) : Fleck v j :=
  {φ with blot := {φ.blot with w}}

private lemma driven_zone {i d d'} (le : d' ≤ d)
    (cost : ∀ k, w k * d' ≤ φ.blot.w k * d) :
    φ.zone i d ⊆ (φ.driven w).zone i d' :=
  fun _ ⟨z, a, c, b⟩ => ⟨z, a, c.dilate le cost, b⟩

lemma soaked_of_driven {R : Province l} {e} (le : φ.blot.w ≤ w)
    (soak : (φ.driven w).Soaked U R e) : φ.Soaked U R e := by
  filter_upwards [soak] with i soaked
  intro x s pos lt
  obtain ⟨t, one, h⟩ := soaked x s pos lt
  exact ⟨t, one, (φ.driven w).driven_zone (w := φ.blot.w) le_rfl
    (fun k => mul_le_mul_of_nonneg_right (le k) pos.le) h⟩

private lemma bill {z z' d d' : ℝ} (pos : 0 < z') (hd : 0 < d) (eqn : z' * d' = z * d)
    (bound : ∀ k, z * w k ≤ z' * φ.blot.w k) (k) :
    w k * d' ≤ φ.blot.w k * d := by
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_left_comm, eqn, ← mul_assoc, ← mul_assoc, mul_comm (w k)]
  exact mul_le_mul_of_nonneg_right (bound k) hd.le

end Fleck

namespace KH.Permit

open Combinatorics.Langlands

open Emission Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {B : Backdrop} [QLinear B.N]
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  [Serre.Available.{0}] {D : Daylight S} {c : Census}
  {v : Stay h.plate U y} {φ : Fleck (fun i => (v.T i).venue) j}
  {x : Qty} {a z z' : ℚ}
  (P : Permit D c h)
  (morn : Morning D U v.T v.g φ a)
  (live : XP.Live v.g a x z)
  (le : z ≤ z')
  (bound : ∀ i, (z : ℝ) * w i ≤ (z' : ℝ) * φ.blot.w i)

include P morn live le bound

/-- Variant of `soft_wax`: change depth to allow for changing speed too. -/
private lemma overtake_wax (pos : 0 < z)
    {A} (q : Load v.d v.g x A) (k k' : v.labels)
    (wk : WaxYears v.d v.T φ z (v.unfoldYear k A))
    (wk' : WaxYears v.d v.T (φ.driven w) z' (v.unfoldYear k' A)) :
    v.Soft (v.unfoldYear k A) (v.unfoldYear k' A) := by
  apply tendsto_epoch v.d.epoch
  filter_upwards [P.shifts morn q live pos, wk, wk']
  rintro i ⟨t, r⟩ wax wax'
  apply r.wins k wax k'
  refine Lease.backscale (L' := v.lease (φ.driven w) t A i)
    (Rat.cast_pos.mpr pos) (Rat.cast_le.mpr le) ?_ ?_
  · rintro n d d' hd dle eqn _ ⟨⟨hj, p⟩, ok⟩
    exact ⟨⟨hj, φ.driven_zone dle (φ.bill (Rat.cast_pos.mpr (pos.trans_le le)) hd eqn bound) p⟩, ok⟩
  · apply ((Terrain.wax_pass_iff _ _ _ _ _ _ _ _ _).mp ?_).1
    intro n
    filter_upwards [wax' n, r.lot] with a ha ha'
    dsimp only [Stay.unfoldYear] at ha
    rw [ha'] at ha
    exact ha

/--
Overtake by means of yaw `z' ≥ z`, subject to the relative speed
bound (`bound`: old speed × new yaw covers new speed × old yaw).
Direction: the coupon on the new speeds `w` inclusively overtakes,
i.e. is below the original coupon in the limit.
-/
lemma overtake [PrintedKit] [SprintKit] {n k} {r r' : I → Ribbon m.outpost S}
    (zero : ∀ i j, r i 0 j = ⊥)
    (zero' : ∀ i j, r' i 0 j = ⊥)
    (wax : 0 < z → ∀ {A t}, Tier v.d v.g k x A t →
      WaxYears v.d v.T φ z (v.gem r z A) ∧
      WaxYears v.d v.T (φ.driven w) z' (v.gem r' z' A))
    (W : I → ℝ) :
    OrdLE (v.test n k) x (v.coupon W r' z') (v.coupon W r z) := by
  intro A t mark
  have q := v.test_tier mark
  have soft : v.Soft (v.gem r z A) (v.gem r' z' A) := by
    rcases live.nonneg.eq_or_lt with eqz | pos
    · subst z
      simp only [Stay.Soft, Stay.gem, zero, gap_bot_left, zero_div]
      exact tendsto_const_nhds
    · obtain ⟨first, second⟩ := wax pos q
      exact P.overtake_wax morn live le bound pos q.load
        (fun i => r i z) (fun i => r' i z') first second
  -- The squeeze of the ledger, on coupons.
  change Tendsto (plateQuote v.sta (v.coupon W r' z') (v.coupon W r z) A t) U.f (𝓝 0)
  apply squeeze_zero' _ _ soft
  · filter_upwards [P.charges q] with i hi
    rw [v.quote]
    exact div_nonneg (gap_nonneg ..) hi.fare_pos.le
  · filter_upwards [P.charges q, Stay.alike (r := r) (z := z) W q.load,
      Stay.alike (r := r') (z := z') W q.load] with i hi eq eq'
    rw [v.quote, ← eq, ← eq', ← v.quote]
    exact hi.compare W (fun _ => zero' i) (fun _ => zero i)

end KH.Permit

end OAI.NumberTheory.Langlands.LatticeModifications
