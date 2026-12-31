module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Records.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Volume calibration

Rates *per meal length* are the natural numerical invariants in
`Terminus`. But we can quite often predict the scaling of meal volume
itself, on arbitrary common widths.

* Across a rise, compare marker units on high buoys.
* Across a calendar, it can suffice to compare at the canonical scale,
  provided we have stickers on that scale: on a canonical sticker
  choose an auxiliary wire that retains its rank.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type}
variable {σ : Theme I} {τ : Theme J}
variable {U : UFrame I} {V : UFrame J}


open Stereo Filter Topology

variable {x : Years K σ} {y : Years K τ}
variable {F H : Face} {m : σ.Records} {n : τ.Records}
variable {q : Qty} {r c : ℝ}

/-- Focal sticker on the canonical marker. -/
def Spotlight (U : UFrame I) (F : Face) (m : σ.Records) (q : Qty) :=
  ∃ A, Sticker.Focal ⟨A,m.mark F,q⟩ (m.station U F)

omit [Serre.Available] in
lemma buoy_mass {t : Buoy I K} (h : Afloat (x.harbor U F m) t c) :
    Tendsto (fun i => (x i).rank (t.aux i) * (m.scale i).unit (t.mark i)) U.f (𝓝 c) := by
  refine h.mass.congr' (.of_forall fun i => ?_)
  dsimp only
  exact congrArg (· * _) (weight_word (x.machine m) t.bag (fun j => (x j).wires (t.aux j)) i)


lemma calibrated
    {B : Bight (x.harbor U F m) (y.harbor V H n)} (G : Bridge B)
    (X : Geo (x.harbor U F m)) (Y : Geo (y.harbor V H n))
    {t : Buoy I K} (h : Afloat (x.harbor U F m) t 1)
    (rank : ∀ᶠ j in V.f, (y j).rank (t.aux (B.g j)) = (x (B.g j)).rank (t.aux (B.g j)))
    (rate : Tendsto (fun j => (m.scale (B.g j)).unit (t.mark (B.g j)) /
      (n.scale j).unit (t.mark (B.g j))) V.f (𝓝 r)) :
    Y.vol t.fare = r * X.vol t.fare := by
  have k := G.float X Y h
  have p := (buoy_mass h).comp G.follow.tendsto
  have e : 1 = (1 * X.rate Y t.fare) * r := by
    apply tendsto_nhds_unique p
    refine ((buoy_mass k).mul rate).congr' ?_
    filter_upwards [rank] with j rk
    change (y j).rank (t.aux (B.g j)) * (n.scale j).unit (t.mark (B.g j)) * _ = _
    rw [rk, mul_assoc, mul_div_cancel₀ _ ((n.scale j).unit_pos _).ne']
    rfl
  rw [one_mul, Geo.rate, div_mul_eq_mul_div] at e
  have ne := (Y.pos (G.follow.white h.white)).ne'
  rw [eq_div_iff ne, one_mul, mul_comm] at e
  exact e

theorem calibrate_rise {m' : σ.Records}
    (G : Bridge (Bight.rise x U F m H m'))
    (X : Geo (x.harbor U F m)) (Y : Geo (x.harbor U H m'))
    (rate : Theme.Rate U F m.kit m.scale m'.scale r) (w : F.White q) :
    Y.vol q = r * X.vol q := by
  obtain ⟨_, ex⟩ := X.stores
  obtain ⟨t, rfl, _, v, h⟩ := ex _ w 1 zero_lt_one
  refine calibrated G X Y h (.of_forall fun _ => rfl) (rate _ ?_)
  filter_upwards [v.focal.forMark, v.focal.marked, v.focal.allowed.valid] with i a b c
  exact ⟨a,b.1.subset.trans c⟩


theorem calibrate_lens
    {p : x.Buttons} {s : ℕ → ℕ} (hx : Primed U p s F m)
    {b : U.Branch V} {k : Calendar x b y} {plug : (k.harbor F m n).Plugged}
    (G : Bridge (Bight.lens plug))
    (X : Geo (x.harbor U F m)) (Y : Geo (y.harbor V F n))
    (st : k.Stable) (rate : m.Rate b.reindex n F r) (spot : Spotlight U F m q) :
    Y.vol q = r * X.vol q := by
  -- same payment as Calendar.Match.wired, but we retain rank equality.
  let price i := (m.scale i).payment (m.mark F i)
  have need : ∀ᶠ i in U.f, ∃ a : K, (x i).rank a = price i ∧
      ∀ᶠ j in (b.over i).f, (y j).rank a = price i :=
    st.changes.mono fun i z => z.coins _ ((m.scale i).payment_pos _)
  obtain ⟨a,ha⟩ := U.eventually_exists.mp need
  obtain ⟨A,f⟩ := spot
  let t : Buoy I K := ⟨⟨A,m.mark F,q⟩, a⟩
  have h : Afloat (x.harbor U F m) t 1 := by
    refine (buoy_valid (a := t) hx f ?_).2
    obtain ⟨_,age⟩ := hx.age
    exact (age.decks.unit_normal m.scale).congr'
      (ha.mono fun i w => congrArg (· * _) w.1.symm)
  refine calibrated G X Y h ?_ rate.tendsto
  change ∀ᶠ j in V.f, (y j).rank (a (b.base j)) = _
  apply b.eventually_iff.mpr
  refine ha.mono fun i w => ?_
  filter_upwards [w.2,b.back i] with j h e
  subst i
  exact h.trans w.1.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
