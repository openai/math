module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Vote
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep

/-!
# Gale core API (Paper 4 sweep)

A tour assembles jobs in a venue. Each is one leaf, with geometry and
dilations assigned as in station coupons. Here the main result is put in
interface form `TourAPI`. It converts a certificate about sweeping
**warm trajectories** to a potential with the arc properties on the
**poses**. The latter includes uniform relative errors even at fixed
speed (important for iteration). This is our version of force:potential,
adapted to the curvature tests needed downstream.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup MGL Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Clock contribution of one summand. -/
def voice (S : FieldSetup F) (b : S.clock.Summand) (t : S.clock.Color) : S.clock.Panel → ℝ :=
  fun a => if S.clock.reads a = b then S.clock.vote t a else 0

/-- Voltage coefficients of a single leaf job, by panel at its slot. -/
def donation (S : FieldSetup F) (j : LeafJob S.chassis) (t : S.clock.Color) :
    S.clock.Panel → ℝ :=
  ∑ r : j.Row,
    (j.wt r * j.amp * Real.exp (-j.shift r)) •
      voice S (S.chassis.summand j.m j.l r)
        (S.clock.variantColor t (S.chassis.variant j.m j.l r))

/-- Slot, side, color and source of trajectory label for each job. -/
structure Tour (v : Venue l y) (Z : Finset ℕ) {ι : Type} (_J : ι → LeafJob S.chassis) where
  slot : ι → Z
  side : ι → Bool
  color : ι → S.clock.Color
  label : ι → v.Pose Z → AutoSpace S.n F

namespace Tour
variable {v : Venue l y} {Z : Finset ℕ} {ι : Type} {J : ι → LeafJob S.chassis}
  (t : Tour v Z J)

def site (i : ι) (x : v.Pose Z) : (v.quake (t.slot i)).Site (t.side i) where
  string := (x.pair (t.slot i)).string (t.side i)
  label := t.label i x

/-- Route supplied to Sweep (unwarmed). -/
def routes (x : v.Pose Z) : Rates.Routes J p := fun i r =>
  ((t.site i x).traj
    (S.dial (t.color i) (S.chassis.variant (J i).m (J i).l r))
    (S.chassis.summand (J i).m (J i).l r)).shift ((J i).shift r)

/-- Total voltage coefficients. -/
def votes [Fintype ι] : Arrays S Z :=
  fun z s => ∑ i, if t.slot i = z ∧ t.side i = s then donation S (J i) (t.color i) else 0

/-- Fixed-cost geometry bounds. -/
structure InBounds (K : ℝ) (allowed : Set (v.Pose Z)) : Prop where
  ordered (i) : t.color i ∈ closure {c | Ordered p (y (t.slot i)) (t.side i) c}
  norm_le (i) : ‖t.color i‖ ≤ K
  label (i) {x x' : v.Pose Z} :
    x.label = x'.label → x.offset = x'.offset → t.label i x = t.label i x'
  bounded (x) (hx : x ∈ allowed) (i r) : (t.routes x i r).Bounded K

end Tour

/-- Conversion from a sweep certificate fitting the rain to the Forecast,
uniform in positive window and pole budget from zero to a fixed multiple
of the window. -/
def Converts {v : Venue l y} {Z : Finset ℕ} {ι : Type} [Fintype ι] {J : ι → LeafJob S.chassis}
    (t : Tour v Z J) (allowed : Set (v.Pose Z)) (w : Arrays S Z) (N : ℕ) (ε B C δ : ℝ) :
    Prop :=
  ∀ H, 0 < H → ∀ P ∈ Set.Icc 0 (B * H), ∀ α, 0 < α → ∀ (rain : v.Pose Z → ℝ) cost,
    Rates.Sweeps J p H α C δ cost →
    (∀ x ∈ allowed, rain x = Rates.scan H α (cost (t.routes x))) →
      Nonempty (Forecast v Z rain allowed w H P ε N)

/-- Gale theorem, quantitative. Speeds may depend on chip. -/
class TourAPI : Prop where
  forecast {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} (l : S.Scope p) (y : ℕ → S.QuakeShape) (Z : Finset ℕ)
      (N : ℕ) (ε : ℝ) (he : 0 < ε) (B K K' : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ θ : Chip → ℝ,
      ∀ (v : Venue l y) {ι : Type} [Fintype ι] (J : ι → LeafJob S.chassis)
        (t : Tour v Z J) (allowed : Set (v.Pose Z)) (w : Arrays S Z),
        t.InBounds K allowed →
        dist t.votes w ≤ η →
        ∑ i, (J i).aperture ≤ K' →
        (∀ i, θ (J i).x ≤ (J i).m.M) →
        Converts t allowed w N ε B C δ

/-- Convenient limit version. -/
lemma converted [TourAPI] {I : Type*} {U : UFrame I} {Z : Finset ℕ}
    {v : I → Venue l y} {ι : I → Type} [∀ i, Fintype (ι i)] {J : ∀ i, ι i → LeafJob S.chassis}
    {t : ∀ i, Tour (v i) Z (J i)} {allowed : ∀ i, Set ((v i).Pose Z)} {w : Arrays S Z}
    {K : ℝ} (hb : ∀ᶠ i in U.f, (t i).InBounds K (allowed i))
    (hw : Tendsto (fun i => (t i).votes) U.f (nhds w)) (hj : Rates.FastJobs U J)
    (N : ℕ) (ε : ℝ) (he : 0 < ε) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in U.f, Converts (t i) (allowed i) w N ε B C δ := by
  obtain ⟨K', hk⟩ := hj.aperture
  obtain ⟨C, hc, δ, hd, η, heta, θ, h⟩ := TourAPI.forecast l y Z N ε he B K K'
  refine ⟨C, hc, δ, hd, ?_⟩
  filter_upwards [hb, hw.eventually (Metric.ball_mem_nhds w heta), hk, hj.uniform θ] with i a b c d
  exact h _ _ _ _ _ a (le_of_lt (Metric.mem_ball.mp b)) c (fun j => (d j).1)

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
