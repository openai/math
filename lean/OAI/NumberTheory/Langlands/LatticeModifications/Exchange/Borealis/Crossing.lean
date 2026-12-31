module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Aurora
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# The route to Winter and a coupon forecast

Growth bound at order m for any visible Y coupon, based on the fixed viewing
geometry. For that bound no `plus` Deal or approximate carrier comparison is needed.

Each deposit crosses: it yields the Winter Week conditions, using
one `plus` Deal for each available sample at its particular scale.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum Filter Rink WinterClub
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
variable {M ι : Type} {x y : Hall S} {g : Game x y M ι}
variable {b : Booth y} {c : Cut b} {t : ℝ}

/-- Warm.Viewer estimate for tickets at the unit. -/
private theorem coupon_estimate (ticket : Ticket g b t)
    {Z} {f : Mor Z (y.w (tUnit S))} (h : encloses c (tUnit S) f) :
    |g.ψ (y.cat.unpack Z)| ≤ t * (1 / 250 * len S (y.wire b.box)) := by
  refine (ticket.bound _).trans (mul_le_mul_of_nonneg_left ?_ ticket.nonneg)
  refine (ticket.good.projects.cost_pos h.1.source).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine ((len _).monic_le (h.1.monic _)).trans ?_
  refine ((len _).iso ((y.atom b.box).run _)).ge.trans ?_
  rw [ticket.good.scale.len_eq, len_tObj, len_tUnit, mul_one]

end

namespace Itinerary

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}
variable {H : Face} {wide' : Qty → Prop} {M : Type} [GeneralizedBooleanAlgebra M]
variable (x : Bare e F m c wide) (u : Paid e F m c t a pose) (y : Bare e H m c wide')
variable (d : Deal y.hall x.hall M) (g : Game u.hall y.hall M (Option F))
variable {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
variable (q : Geography W) (area : M → ℝ) (s : ℕ → ℕ)

variable {x u y d g q area s}
variable (k : Itinerary x u y d g q area s)

private def weight : ℝ := ∑ᶠ j, q.P (k.course.v j)

private theorem mass_box
    (scale : ∀ (r : ℝ), 0 < r → ∀ z, q.P (r • z) = r ^ (g.m + g.m) * q.P z)
    {n : ℚ} (hn : 0 < (n : ℝ)) {my} (east : k.East n my) (P) :
    len _ (y.hall.batch.wire (my.booth k.py.budget P).box) =
      (n : ℝ) ^ (g.m + g.m) * k.weight := by
  let := Fintype.ofFinite k.J
  change len _ (bipro (fun j : k.J => y.hall.wire (my.tile (Party.face j)))) = _
  rw [Length.apply_bipro, weight, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [k.watch.whole]
  exact (congrArg q.P (east.pass.width j)).trans (scale _ hn _)

include k in
theorem forecast [WelcomeAPI] : ForecastBound u y g q := by
  intro scale
  let w := k.T * (1 / 250 * k.weight)
  let b := g.ψ (y.hall.cat.unpack (y.hall.w (tUnit _)))
  refine ⟨|w| + (1 + |b|), by positivity, fun pose => ?_⟩
  have good := k.watch.game.choose_spec.left.batch
  filter_upwards [eventually_ge_atTop 1, k.mosaics, k.core_lift pose] with n hn east lift
  intro t core Z φ coupon
  obtain ⟨my, east⟩ := east
  choose i σ fee using lift t core my east
  obtain ⟨P, ticket⟩ := east.ticket
  have sees := Party.encloses_tiles my k.py.budget (fun j => (σ j).incl.range) P good _ φ
    (fun j => coupon (σ j) (fee j))
  have est := coupon_estimate ticket sees
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' := one_pos.trans_le hn
  rw [k.mass_box scale hn' east P, pow_add] at est
  refine (abs_sub _ b).trans ?_
  rw [add_mul]
  refine add_le_add (est.trans ?_) ?_
  · calc
      _ = w * (n : ℝ) ^ g.m := by unfold w; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  · exact (le_add_of_nonneg_left one_pos.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))

variable {Ω : M} {η value : ℝ}
variable {pose₀ : Qty → ℚ → Prop} {t₀ : XP.Narrow (f.years I)}
variable {core : Paid e H m c t₀ a pose₀} {plus : Deal core.hall x.hall M}
variable {shift n : ℚ}

theorem camp_inner (samp : Sample x u y d g q area s Ω η value core plus shift n) :
    Inner k.course (k.collar η shift) d plus (span x q) (span y q)
      (ramp x u) (ramp y core) Ω area where
  plus_good := let ⟨_, h⟩ := samp.plays; ⟨_, h.batch⟩
  pull hf i ω := by
    obtain ⟨σ, rfl, rfl⟩ := hf
    exact samp.pull σ i ω
  bound {i j z l _ _} hz hx le hf := by
    obtain ⟨τ, rfl, rfl⟩ := hf
    change 0 < _ + (shift : ℝ) at hx
    have h := samp.bound (i := i) τ le (by exact_mod_cast hz) (by exact_mod_cast hx)
    rw [k.watch.reach_add] at h
    exact h
  carrier hz hx le he hf := by
    obtain ⟨τ, rfl, rfl⟩ := hf
    obtain ⟨σ, r, rfl⟩ := he
    rw [← r] at hx
    change _ = _ + (shift : ℝ) at r
    have h := samp.carrier σ τ le (by exact_mod_cast hz) (by exact_mod_cast hx)
      (by exact_mod_cast r)
    rw [k.watch.reach_add] at h
    exact h

theorem crossing [CanvasLaw] [WelcomeAPI]
    (h : Deposit x u y d g q area s Ω η value) :
    ∃ shift, Week g k.course (k.collar η shift) d (span x q) (span y q)
      (position x) (ramp x u) Ω area value := by
  obtain ⟨p, shift, v, hv, freq⟩ := h
  refine ⟨shift, k.exc η shift, v, hv, fun ε hε => scale_limit.frequently ?_⟩
  refine (freq.and_eventually (k.days p Ω η shift ε hε)).mono ?_
  rintro n ⟨⟨_, core, plus, samp⟩, day⟩
  exact ⟨_, plus, _, k.camp_inner samp, day _ _ _ _ samp⟩

end Itinerary

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
