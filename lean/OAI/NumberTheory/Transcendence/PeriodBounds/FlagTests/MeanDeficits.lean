module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CountableCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Balance

/-!
# ArithmeticOrbits deficits

An observable loss for a pair of probes: at any sequence
of supported samples, how much the warm call falls short
of the cold one. Take its mean, in a sense defined using
any actual revenues converging to that observation.

Adapts Conjecture.Template.Repeat.Deficit; cf. FieldComparison.Vane.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open ExactCosts Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Screen
open SectorLimits (FiniteEdge)

variable {ι : Type} {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {S : Set RPlace} {v : RPlace}

lemma weighing_fin [ColdSwitchLaws] [Slate] [FiniteEdge]
    (D : ι → Roof K S) (hv : v ∈ S) (eff : ∀ i, HasSwitchBounds (D i) v hv)
    {w : ValuedScale ι} {b : ColdModel w} (h : b.RealizesProfiles (profiles D))
    {k : ℝ} (hk : ∀ᶠ i in w.U, w.t i ≤ k*w.step i)
    {X : Safe w} {x y : Track X} (mat : Matched x y)
    (a : Booth x y) (s : ℝ) (m : Mount v) : VaryingSwitchControl x y a b s m D hv k :=
  switchPriceControl D hv m h hk mat a s h.sharp_wire (fun i =>
    (eff i).finite (mat.left i) (mat.right i) (mat.colors_eq i) ..)

abbrev Mount.mood (m : Mount v) (b : ChargeScale ι) : ValuedScale ι :=
  { b with fire := m.fire }

open ThermalPrice
open GHZ (Tile)
open Tensor.Flat (Profile)

/-- Expectations on supported prices. Exposed at this generality to
reuse also for the Conjecture.Select route (positive functional). -/
structure Economy (m : Mount v) (D : Profile) (t step : ℝ) where
  good : Warm v t → Prop
  skirt {q} : good q → ∀ d, Skirt D ⊥ (.id _) (m.wheel q d)
  E : (Warm v t → ℝ) → ℝ
  spends : (Warm v t → ℝ) → Prop
  upper {f} : spends f → ∃ q : {q // good q}, E f ≤ f q + step
  const c : spends (fun _ => c)
  E_const c : E (fun _ => c) = c
  add {f g} : spends f → spends g → spends (f + g)
  E_add {f g} : spends f → spends g → E (f + g) = E f + E g
  neg {f} : spends f → spends (-f)
  E_neg {f} : spends f → E (-f) = - E f
  abs {f} : spends f → spends (fun q => |f q|)
  bid {X : Type} [Fintype X] [Nonempty X] {p q : Tile X} :
    InMat ⊥ p.gen.mat → InMat ⊥ q.gen.mat → ∀ a d s, spends (ask p q a d s m)
  slide {X : Type} [Fintype X] [Nonempty X] {p q : Tile X} :
    InMat ⊥ p.gen.mat → InMat ⊥ q.gen.mat → ∀ k y d s,
      E (ask (p.slide k) (q.slide k) ((p.slide k).box (q.slide k) (k+y)) d s m) =
      E (ask p q (p.box q y) d s m)

/-- Experiment with expectations and a matching bank. -/
structure Scope (ι : Type) (D : ι → Profile) (v : RPlace) where
  m : Mount v
  b : ChargeScale ι
  n : ColdModel (m.mood b)
  snow : n.RealizesProfiles D
  pay i : Economy m (D i) (b.t i) (b.step i)

namespace Scope

variable {D : ι → Profile} (w : Scope ι D v)

abbrev mood := w.m.mood w.b
abbrev Slip (i : ι) := Warm v (w.b.t i)
abbrev Read := ∀ i, {q : w.Slip i // (w.pay i).good q}

abbrev oven (q : w.Read) := w.m.oven w.b (fun i => (q i).val) w.n.side

lemma pair (q : w.Read) : PairingV (w.oven q) w.n D :=
  ⟨w.snow,rfl,.of_forall (fun i => (w.pay i).skirt (q i).property _),w.m.armed⟩

/-- Limit of expected revenues. -/
structure Returns (g : ∀ i, w.Slip i → ℝ) (f : w.Read → ℝ) (s : ℝ) : Prop where
  point (q : w.Read) : Tendsto (fun i => g i (q i)) w.b.U (𝓝 (f q))
  spends i : (w.pay i).spends (g i)
  mean : Tendsto (fun i => (w.pay i).E (g i)) w.b.U (𝓝 s)

namespace Returns
open OAI.Analysis

lemma const (c : ℝ) : w.Returns (fun _ _ => c) (fun _ => c) c :=
  ⟨fun _ => tendsto_const_nhds, fun i => (w.pay i).const _, by simp [Economy.E_const]⟩

variable {w} {g g' : ∀ i, w.Slip i → ℝ} {f f' : w.Read → ℝ} {s s' : ℝ}

lemma add (h : w.Returns g f s) (k : w.Returns g' f' s') :
    w.Returns (g + g') (f + f') (s + s') :=
  ⟨fun q => (h.point q).add (k.point q), fun i => (w.pay i).add (h.spends i) (k.spends i),
    (h.mean.add k.mean).congr fun i => ((w.pay i).E_add (h.spends i) (k.spends i)).symm⟩

private lemma neg (h : w.Returns g f s) : w.Returns (-g) (-f) (-s) :=
  ⟨fun q => (h.point q).neg, fun i => (w.pay i).neg (h.spends i),
    h.mean.neg.congr fun i => ((w.pay i).E_neg (h.spends i)).symm⟩

private lemma upper (h : ∀ i, (w.pay i).spends (g i)) :
    ∃ q : w.Read, ∀ i, (w.pay i).E (g i) ≤ g i (q i) + w.b.step i :=
  Classical.axiomOfChoice fun i => (w.pay i).upper (h i)

lemma le (h : w.Returns g f s) (k : w.Returns g' f' s') (a : f ≤ f') : s ≤ s' := by
  have z := h.add k.neg
  obtain ⟨q,hq⟩ := upper z.spends
  have r := le_of_tendsto_of_tendsto' z.mean ((z.point q).add w.b.step_zero) hq
  rw [add_zero, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, ← sub_eq_add_neg] at r
  exact sub_nonpos.mp (r.trans (sub_nonpos.mpr (a q)))

lemma eq (h : w.Returns g f s) (k : w.Returns g' f' s') (a : ∀ q, f q = f' q) : s = s' :=
  le_antisymm (h.le k (fun q => (a q).le)) (k.le h (fun q => (a q).ge))

lemma earn (a : ∀ q : w.Read, Tendsto (fun i => g i (q i)) w.b.U (𝓝 (f q)))
    (h : ∀ i, (w.pay i).spends (g i)) : ∃ s, w.Returns g f s := by
  obtain ⟨q,hq⟩ := upper h
  obtain ⟨p,hp⟩ := upper fun i => (w.pay i).neg (h i)
  refine ⟨_,a,h,
    tendsto_trim_bounded
      ((trim_tendsto_iff.mpr ((a p).neg.add w.b.step_zero).neg).symm.trans_le
        (trim_mono (.of_forall fun i => ?_)))
      ((trim_mono (.of_forall hq)).trans_eq
        (trim_tendsto_iff.mpr ((a q).add w.b.step_zero)))⟩
  exact neg_le.mp (((w.pay i).E_neg (h i)).symm.trans_le (hp i))

end Returns

variable [ColdSwitchLaws] [Slate] {X : Safe w.mood}

/-- Visible probe. -/
structure Ray (X : Safe w.mood) where
  t : Track X
  lit : t.NormalizedTrack
  gem : w.n.screen.Gem t

namespace Ray
variable {w}

omit [Slate] in
lemma frost (x : w.Ray X) : ColdFrame w.n x.t := ⟨x.lit,x.gem.frame⟩

abbrev ice (x : w.Ray X) := w.n.screen.view x.t
abbrev fire (x : w.Ray X) (q : w.Read) := (live (w.oven q)).view x.t

end Ray

def deficit (x y : w.Ray X) (s : ℝ) (q : w.Read) : ℝ :=
  call x.ice y.ice s - call (x.fire q) (y.fire q) s

lemma deficit_nonneg (x y : w.Ray X) (s : ℝ) (q : w.Read) :
    0 ≤ w.deficit x y s q :=
  sub_nonneg.mpr ((w.pair q).call_le x.frost y.frost s)

def gain (x y : w.Ray X) (a : Booth x.t y.t) (s : ℝ) (i) (q : w.Slip i) : ℝ :=
  a.ice (D i) i (w.n.side i) s -
    a.quoteAt i (w.m.wheel q (w.n.side i)) s

lemma earns (x y : w.Ray X) (s : ℝ) (a : Booth x.t y.t) :
    ∃ r, w.Returns (w.gain x y a s) (w.deficit x y s) r :=
  Returns.earn
    (fun q =>
      ((w.pair q).snow_bids x.frost y.frost a tendsto_const_nhds).sub
        ((w.pair q).warm_bids x.frost y.frost a tendsto_const_nhds))
    (fun i => (w.pay i).add ((w.pay i).const _)
      ((w.pay i).neg ((w.pay i).bid (x.lit i).rat (y.lit i).rat (a.bin i) _ _)))

def loss (x y : w.Ray X) (s : ℝ) : ℝ := (w.earns x y s (.zero ..)).choose

lemma earns_loss (x y : w.Ray X) (s : ℝ) (a : Booth x.t y.t) :
    w.Returns (w.gain x y a s) (w.deficit x y s) (w.loss x y s) := by
  obtain ⟨r,h⟩ := w.earns x y s a
  rwa [loss, ← h.eq (w.earns x y s (.zero ..)).choose_spec (fun _ => rfl)]

lemma returns (x y : w.Ray X) (s : ℝ) :
    w.Returns (w.gain x y (.zero ..) s) (w.deficit x y s) (w.loss x y s) :=
  w.earns_loss ..

lemma loss_mean (x y : w.Ray X) (s : ℝ) (a : Booth x.t y.t) :
    Tendsto (fun i => a.ice (D i) i (w.n.side i) s -
        (w.pay i).E (ask (x.t.tile i) (y.t.tile i) (a.bin i) (w.n.side i) s w.m))
      w.b.U (𝓝 (w.loss x y s)) := by
  refine (w.earns_loss x y s a).mean.congr fun i => ?_
  have z := (w.pay i).bid (x.lit i).rat (y.lit i).rat (a.bin i) (w.n.side i) s
  refine ((w.pay i).E_add ((w.pay i).const _) ((w.pay i).neg z)).trans ?_
  rw [Economy.E_const,(w.pay i).E_neg z,← sub_eq_add_neg]

lemma loss_nonneg (x y : w.Ray X) (s : ℝ) : 0 ≤ w.loss x y s :=
  (Returns.const w 0).le (w.returns ..) (w.deficit_nonneg x y s)

lemma loss_zero (x y : w.Ray X) (s : ℝ) (a : Booth x.t y.t) (h : w.loss x y s = 0) :
    Tendsto (fun i => (w.pay i).E fun q => |w.gain x y a s i q|) w.b.U (𝓝 0) := by
  have r := w.earns_loss x y s a
  obtain ⟨z,k⟩ := Returns.earn (fun q => (r.point q).abs) (fun i => (w.pay i).abs (r.spends i))
  rw [k.eq r (fun _ => abs_of_nonneg (w.deficit_nonneg ..)),h] at k
  exact k.mean

lemma loss_reflect (x y : w.Ray X) (s : ℝ) : w.loss x y s = w.loss y x (-s) := by
  refine (w.returns ..).eq (w.returns ..) fun q => ?_
  have cold z : vol (Ray.ice z) = 0 := (z : w.Ray X).gem.frame.vol_view z.lit
  have hot z : vol (Ray.fire z q) = 0 := ((w.pair q).live_frame (z : w.Ray X).frost).vol_view z.lit
  unfold deficit
  rw [sub_eq_sub_iff_sub_eq_sub,call_reflect,call_reflect,
    vol_shift,vol_shift,cold,cold,hot,hot]

lemma loss_bound (x y x' y' : w.Ray X) (s : ℝ) :
    w.loss x y s ≤ w.loss x' y' s + 2*(dist x.ice x'.ice + dist y.ice y'.ice) := by
  refine (w.returns ..).le ((w.returns ..).add (Returns.const ..)) fun q => ?_
  have c := dist_call_le x.ice y.ice x'.ice y'.ice s s
  have e := dist_call_le (x.fire q) (y.fire q) (x'.fire q) (y'.fire q) s s
  simp only [Real.dist_eq, sub_self, abs_zero, add_zero, abs_le] at c e
  have d (a b : w.Ray X) : dist (a.fire q) (b.fire q) ≤ dist a.ice b.ice :=
    (w.pair q).dist_le a.frost b.frost
  simp only [Pi.add_apply,deficit]
  linear_combination c.2 + e.1 + d x x' + d y y'

lemma loss_congr {x y x' y' : w.Ray X} (hx : x.ice = x'.ice) (hy : y.ice = y'.ice) (s : ℝ) :
    w.loss x y s = w.loss x' y' s :=
  le_antisymm
    (by simpa [hx,hy] using w.loss_bound x y x' y' s)
    (by simpa [hx,hy] using w.loss_bound x' y' x y s)

open scoped unitInterval in
lemma loss_chain {x y k : w.Ray X} {u : I}
    (h : k.ice = CAT.chord x.ice y.ice u) (s : ℝ) :
    w.loss x k (u*s) + w.loss k y ((1-(u:ℝ))*s) ≤ w.loss x y s := by
  refine ((w.returns ..).add (w.returns ..)).le (w.returns ..) fun q => ?_
  have c := call_from_chord y.ice x.ice s (σ u)
  rw [CAT.chord_symm,unitInterval.coe_symm_eq] at c
  rw [Pi.add_apply,deficit,deficit,deficit,h,call_to_chord,c]
  have t := call_triangle (x.fire q) (k.fire q) (y.fire q) (u*s) ((1-(u:ℝ))*s)
  rw [← add_mul,add_sub_cancel,one_mul] at t
  linear_combination t

/-- Square-root loss estimate for width-matched pairs of probes. -/
def Bridge : Prop :=
  ∃ A : ℝ, ∀ {X : Safe w.mood} {c}, X.HasRate c → ∀ {x y : w.Ray X},
    Matched x.t y.t → ∀ s, w.loss x y s ≤ A*Real.sqrt c

end Scope
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
