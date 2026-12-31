module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Flank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ReduceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Depth activation at an auxiliary band

Exact adjoin identities use the unclipped brake output (`echo`).
For accounting and pressure also maintain the clipped variant
(`flare`).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


def Tempo.depth (c : Tempo) := c.z 10000
lemma Tempo.depth_pos (c : Tempo) : 0 < c.depth := c.z_pos _

namespace Frame
variable (f) (s : Side)

abbrev bank := f.X s (c.fuel s)
abbrev tower := f.X s.flip (c.head s)
abbrev fuelPix := f.pix s (c.fuel s)
abbrev headPix := f.pix s.flip (c.head s)

/-- Input table. -/
abbrev Fire (S : Static) (A : Alphabet) := (f.fuelPix s).pane → S.Flag A
end Frame

variable {A B : Alphabet} {D : ℝ}

lemma Tail.flag {X Y : Screen S} {w : Beam X Y} (h : w.Fidelity)
    {x : X.Flag A} (hx : Tail x D) : Tail (w.flag x) D :=
  hx.image _ (by simp) (flag_clip w x) (h.dist_le · x)

namespace Setup

variable (h : Setup F C f)
include h

lemma bank (s : Side) : (f.bank s).Active := h.active (c.fuel_good s) s
lemma tower (s : Side) : (f.tower s).Active := h.active (c.head_good s) s.flip

def brake (s : Side) : F.Brake (f.fuelPix s) c.depth :=
  Classical.choice (h.ready.pad (h.bank s) _ (h.panes (c.fuel_good s) _) _ c.depth_pos)

/-- Literal activation. -/
def echo (x : f.Fire s S A) : F.board.Flag A := (h.brake s).apply x

lemma echo_stack (x : f.Fire s S A) (y : f.Fire s S B) :
    h.echo (fun i ↦ stack (x i) (y i)) = stack (h.echo x) (h.echo y) := by
  apply (h.brake s).add

  exact Port.apart _ _

lemma echo_const (s : Side) (x : S.Flag A) :
    h.echo (s := s) (fun _ ↦ x) = F.board.play x := (h.brake s).const x

lemma echo_adjoin (x : f.Fire s S A) (y : S.Flag B) :
    h.echo (fun i ↦ stack (x i) y) = F.board.adjoin (h.echo x) y :=
  (h.echo_stack x (fun _ ↦ y)).trans (by rw [echo_const]; rfl)

lemma echo_run (p : Port A B) (x : f.Fire s S A) :
    h.echo (fun i ↦ S.run p (x i)) = F.board.run p (h.echo x) :=
  (h.brake s).run p x

lemma dist_echo {x y : f.Fire s S A} (hd : ∀ i, dist (x i) (y i) ≤ D) :
    dist (h.echo x) (h.echo y) ≤ D :=
  ((h.brake s).dist_le ..).trans ((f.fuelPix s).dist_paint_le h.slot hd)

lemma mean_echo {x : f.Fire s S A} (hm : ∀ i, (x i).mean = 0) :
    (h.echo x).mean = 0 := by
  simp [echo, (h.brake s).mean, (f.fuelPix s).mean_paint h.slot, hm]

lemma range_echo {x : f.Fire s S A} {a b : ℝ} (hx : ∀ i, (x i).InRange a b) :
    (h.echo x).InRange a b := by
  have hb : Monotone (fun y : f.Fire s S A => h.echo y) := (h.brake s).mono
  constructor
  · simpa [echo_const] using! hb (a := fun _ ↦ .constant a) (b := x) (fun i ↦ (hx i).1)
  · simpa [echo_const] using! hb (b := fun _ ↦ .constant b) (a := x) (fun i ↦ (hx i).2)

lemma tail_echo {x : f.Fire s S A} (hx : ∀ i, Tail (x i) D) :
    Tail (h.echo x) (2*D) := by
  have hn := (hx Classical.ofNonempty).nonneg
  constructor
  · have := h.dist_echo (fun i => (hx i).size)
    simp [echo_const] at this
    tropical [this, hn]
  · intro r hr
    refine (Tail.snap (h.echo fun i => (x i).clip (-r) r) ?_).trans ?_
    · exact h.range_echo fun i => (x i).inRange_clip (by linarith)
    · tropical [h.dist_echo (fun i => (hx i).tail r hr), hr, hn]

/-- Activated surrogate. -/
def flare (x : f.Fire s S A) : F.board.Flag A :=
  h.echo (fun i ↦ (x i).clip (-c.depth) c.depth)

lemma dist_flare {x : f.Fire s S A} (hx : ∀ i, Tail (x i) D) :
    dist (h.flare x) (h.echo x) ≤ D^2/c.depth :=
  h.dist_echo (fun i ↦ (hx i).tail _ c.depth_pos)

lemma tail_flare {x : f.Fire s S A} (hx : ∀ i, Tail (x i) D) :
    Tail (h.flare x) (2*D) :=
  h.tail_echo fun i ↦ (hx i).clip c.depth_pos.le

lemma range_flare (x : f.Fire s S A) :
    (h.flare x).InRange (-c.depth) c.depth :=
  h.range_echo fun i ↦ (x i).inRange_clip (neg_le_self c.depth_pos.le)

def spark (_h : Setup F C f) (x : f.Fire s S A) : (F.slot (f.bank s)).Cut A :=
  F.ignition (f.fuelPix s) c.depth (fun i ↦ (x i).clip (-c.depth) c.depth)

lemma flare_eq (x : f.Fire s S A) :
    h.flare x = F.out c.depth (h.spark x) := by
  apply (h.brake s).apply_eq
  exact fun i => (x i).inRange_clip (neg_le_self c.depth_pos.le)

lemma bank_mass (s : Side) : (f.bank s).mass = c.z (-10000000) :=
  h.mass (c.fuel_good s) s
lemma tower_mass (s : Side) : (f.tower s).mass = c.z 20000000 :=
  h.mass (c.head_good s) s.flip

lemma bank_other (s : Side) : (f.bank s).otherMass ≤ c.z (-800000000) := by
  apply (h.good.pooled.other (c.fuel_good s) s).trans
  tropical unfold [Tempo.z] [h.big.fuel_other s, h.big.stock]

lemma tower_other (s : Side) : (f.tower s).otherMass ≤ c.z (-800000000) := by
  apply (h.good.pooled.other (c.head_good s) s.flip).trans
  tropical unfold [Tempo.z] [h.big.head_other s, h.big.stock]

lemma tower_energy (s : Side) : (f.tower s).energy ≤ c.z (-800000000) :=
  (h.good.energy _ _ (c.head_good s)).2.trans (h.big.head_bills s).1

lemma tower_panes (s : Side) :
    ∑ i, ((f.headPix s).shape i).energy ≤ c.z (-800000000) :=
  (h.good.budget _ _ (c.head_good s)).2.trans (h.big.head_bills s).2

lemma fuel_ok (x : f.Fire s S A) :
    F.fuel (h.spark x) ≤ ↑(c.z (-700000000)) := by
  have p : ∑ i, ((f.fuelPix s).shape i).energy ≤ c.z (-800000000) :=
    (h.good.budget _ _ (c.fuel_good s)).2.trans (h.big.fuel_bills s).2
  apply ((h.brake s).budget _).trans
  apply EReal.coe_le_coe
  tropical unfold [Tempo.z] [p, h.bank_mass s, h.bank_other s, h.big.stock]


lemma apart (hb : FitsBand c.T b) (s t : Side) :
    (f.bank s).Apart (f.X t b) :=
  f.ribbon.apart (h.big.apart_flank hb s _).symm ..

lemma disjoint (s : Side) : (f.bank s).Apart (f.tower s) :=
  f.ribbon.apart (h.big.apart (h.big.half_fuel s)) ..

end Setup

lemma Setup.side_mass (h : Setup F C f) (hb : FitsBand c.T b) (s t : Side) :
    s.mass (f.X t b).thick ≤ c.z 4 := by
  rcases (show s = t ∨ s = t.flip by cases s <;> cases t <;> simp) with rfl | rfl
  · change (f.X s b).mass ≤ _
    rw [h.mass hb.toGood s]
    tropical unfold [Tempo.z] [Tempo.Big.mass_bnd hb, h.big.stock]
  · apply (h.good.pooled.other hb.toGood t).trans
    tropical unfold [Tempo.z] [Tempo.Big.other_bnd hb t, h.big.stock]

lemma Venue.allowance (v : Venue F C f b) (s t : Side) {w : ℝ}
    (hw : c.z (-1000000) ≤ w) :
    Surface.allowance (f.bank s) (f.X t b) (c.z (-700000000)) w ≤
      10 * w * (b.vol t * c.rate b 0) := by
  have hc : (f.X t b).energy ≤ b.vol t * c.rate b 0 := (v.good.energy _ _ v.band).2
  unfold Surface.allowance
  tropical unfold [Tempo.z] [v.bank_mass s, v.big.vol_bnd v.fits t, hc, hw, v.big.stock,
    c.m_rate v.band (le_refl 0), v.side_mass v.fits (f.bank s).side t,
    v.side_mass v.fits (f.bank s).side.flip t]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
