module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.EchoTape
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Follows.Follow
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer
import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Swim

/-!
# Sliver of a signal

After settling on a positive width we can magnify to a second,
infinitesimal width. A raw wire cut prepared **before** magnifying
displays any mark of the sliver that it paid at positive width. And
powered sliver displays can use arbitrary spectators **after**
magnifying.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio

open CategoryTheory.Langlands

open Mirror Filter Hum Crystal Boiler
open scoped Ac ENNReal

variable {I : Type} {g : I → Gear} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {k : ∀ i, Clef (g i) (C i)} {v : Viewport U}
    {P Q R : Wire g} {X Y Z : Aerial C} (x : Radio k v P X)
    (y : Radio k v Q Y) (z : Radio k v R Z)
    {ι : Type} [Fintype ι]

section

variable [∀ i, Subsingleton (Eval (C i))]
variable {D E : Wire g}

def extraFeed (hd : Light D) (he : Light E) :
    (x.extra hd).gain.Feeds (y.extra he).gain (z.extra (light_pair hd he)).gain where
  feed i := ((k i).J.mul (D i).op (E i).op).symm

variable {x y z} {f : Pair P Q R} {d : Aerial.Sends x.target y.target z.target}

set_option backward.isDefEq.respectTransparency.types false in
lemma Follows.power (h : x.Follows y z f d) (hd : Light D) (he : Light E) :
    Follows (x.power D hd) (y.power E he) (z.power _ (light_pair hd he))
      (Hum.power f D E) (d.watt (x.extra hd) (y.extra he) (z.extra _) (extraFeed x y z hd he)) := by
  filter_upwards [h] with i hi
  obtain ⟨b, sq, tune⟩ := hi
  refine ⟨Palet.swim b (D i) (E i),
    (swim_square _ _ _ _ _ _ _ sq.symm).symm, ?_⟩
  refine (swim_map ..).trans ?_
  rw [tune]
  simp [Aerial.Sends.watt, Aerial.Sends.boost]
  rfl

variable [Serre.Available.{0}]

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
lemma off_screen (a : Screen ι (X.base v)) : X.off.screen a = a := by
  cases a
  simp [Aerial.Watt.screen,Aerial.play_off]
  rfl

end

variable {J : Type} {V : UFrame J} (e : Sliver V)

local notation "ρ" => V.prodSnd U

abbrev zoom : Radio (dub ρ k) (e.viewport v) (dub ρ P) (X.outer V) where
  B := dub ρ x.B
  tuner := dub ρ x.tuner
  q := dub ρ x.q
  split := (ρ).tendsto.eventually x.split
  fits := (ρ).tendsto.eventually x.fits

lemma zoom_meter (j) : (x.zoom e).meter j = e.η j.1 * x.meter j.2 :=
  (mul_assoc _ _ _).trans (mul_left_comm ..)

variable [Serre.Available.{0}]

lemma see (a : Cut P) : e.see v x.target (x.signal a) = (x.zoom e).signal (dub ρ a) :=
  e.see_sub v x.target _

/-- Receipt for the magnification. -/
structure Bulb (ι : Type) [Fintype ι] where
  screen : e.Leaf v x.target ι
  base : Cut P
  marks : ℝ → Sb (x.target.base v)
  shows : e.ShowsMarks v x.target screen (x.signal ⊤) (x.signal base) marks

namespace Bulb

variable {e x} (a : x.Bulb e ι)
local notation "r" => x.zoom e

lemma fit_hi : a.screen.hi ≤ (r).signal ⊥ := by
  apply a.shows.upper.trans
  rw [see]
  exact (r).signal_le _

@[instance_reducible]
def dancer : Dancer ι (V.prod U) (dub ρ P) where
  m := (r).meter
  frame := {
    cat := _
    wire := _
    v := (r).voice .rfl
    mask := a.screen }
  tune := (r).tunable .rfl
  fit_lo := by change (r).signal ⊤ ≤ _; rw [signal_top]; exact bot_le
  fit_hi := a.fit_hi

lemma marked {b} (hb : b ≤ a.screen.B) {H} (h : x.signal H = a.marks b) :
    a.dancer.Marked (dub ρ H) b := by
  have eq := a.shows.shows b hb
  rw [← h, see] at eq
  exact eq.le

lemma rolls (one : ∀ i, v.width i = 1) : a.dancer.Rolls (e.s ∘ Prod.fst) (e.η ∘ Prod.fst) := by
  constructor
  · change a.screen.lo ≤ (r).signal _
    apply a.screen.lo_le_hi.trans
    refine le_trans ?_ ((r).signal_floor _).symm.le
    apply le_inf a.fit_hi
    have rolls := a.shows.rolls
    have eq : e.roll v x.target = (r).step (e.s ∘ Prod.fst) := by
      unfold Sliver.roll
      simp only [one,one_mul]
      rfl
    erw [eq, see, show dub ρ (⊤ : Cut P) = ⊤ from rfl, signal_top, Mor.push_le_iff] at rolls
    exact rolls.trans_eq (Mor.pull_bot _)
  · intro p hp
    change (r).signal p = _ at hp
    have eq : ((x.target.outer V).shutter (e.viewport v)).op 1 =
        (r).step (e.η ∘ Prod.fst) := by
      apply congrArg ((x.target.outer V).sound (e.viewport v)).map
      funext j
      exact congrArg (tau · _) (show v.width j.2 * e.η j.1 * 1 = _ by simp [one])
    refine ((r).signal_back p (e.η ∘ Prod.fst)).trans_le ?_
    rw [hp, ←eq]
    exact a.shows.tight

variable [∀ i, Subsingleton (Eval (C i))]

def foot {D} (hd : Light D) : a.dancer.Foot D where
  frame := {
    cat := _
    wire := _
    v := ((r).power D hd).voice (by rw [meter_power]; exact EventuallyEq.rfl)
    mask := ((r).extra hd).screen a.screen }
  size := rfl
  units := rfl
  carry_mask _ _ p h :=
    ((r).signal_power hd p).trans (congrArg _ h)

variable {y z} (b : y.Bulb e ι) (c : z.Bulb e ι)
  {f : Pair P Q R} {d : Aerial.Sends x.target y.target z.target}

lemma tango {T : Set Tolerance} (tunes : ∀ ε, 0 < ε → ∃ t ∈ T, t.ε ≤ ε)
    (hf : x.Follows y z f d) {q}
    (n : Sliver.Negatives q T d a.screen b.screen c.screen) :
    a.dancer.Tango q (dub ρ f) b.dancer c.dancer := by
  have x' : (r).Follows (y.zoom e) (z.zoom e) (dub ρ f) (d.outer V) :=
    (ρ).tendsto.eventually hf
  constructor
  · have sp := (n _ _ _ (Aerial.offFeeds ..)).1
    rw [Aerial.Sends.watt_off,off_screen,off_screen,off_screen] at sp
    exact ⟨_,x'.receives .rfl .rfl .rfl, sp⟩
  · intro ε hε
    obtain ⟨t,ht,le⟩ := tunes ε hε
    refine ⟨t,le,?_⟩
    intro D E hd he
    have sp := n _ _ _ (extraFeed (r) (y.zoom e) (z.zoom e) hd he)
    refine ⟨a.foot hd, b.foot he, c.foot (light_pair hd he), _, ?_, sp.1, sp.2 _ ht⟩
    exact (x'.power hd he).sends (by rw [meter_power]; exact EventuallyEq.rfl)
      (by rw [meter_power]; exact EventuallyEq.rfl) (by rw [meter_power]; exact EventuallyEq.rfl)

end Bulb
end OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio
