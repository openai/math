module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.FiniteStates
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

/-!
# Stage for comparing temperatures

We consider the *same* tiles over many environments, even reindexing
along a colder inner ultrafilter. This module sets up the common data.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

namespace Tile

open Matrix

variable {X : Type} (a : Tile X)

def factor (t : ℝ) : ℂ := Real.exp (a.pay / t)

lemma factor_ne (t : ℝ) : a.factor t ≠ 0 := by simp [factor]

/-- Tile loaded with payment, at temperature t. -/
@[implicit_reducible] def player (t : ℝ) : Gen X where
  portLayout := a.gen.portLayout
  mat := a.factor t • a.gen.mat
  surj v := by
    obtain ⟨u, hu⟩ := a.gen.surj ((a.factor t)⁻¹ • v)
    exact ⟨u, by rw [smul_mulVec, hu, smul_inv_smul₀ (a.factor_ne t)]⟩

lemma player_apply (t : ℝ) (x : X) (p : a.gen.portLayout.port) :
    (a.player t).mat x p = a.factor t * a.gen.mat x p := rfl

/-- Uniform arithmetic, norm and price control. -/
structure Gem [Fintype X] (a : Tile X) : Prop where
  uniform : a.Uniform
  eu : ThermalPrice.eu (ThermalPrice.vec a.gen.mat) ^ 2 = Fintype.card X
  vol (b : VolumeData) : a.gen.vol b + a.pay = 0

end Tile

/-- Common pace data (scale and ultrafilter) and hub side. -/
structure Season (ι : Type) extends Pace ι where
  side : ι → Side

variable {ι : Type}

@[implicit_reducible]
def Season.thermalScale (s : Season ι) : ThermalScale ι where
  U := s.U
  eps := s.eps
  eps_pos := s.eps_pos
  eps_lim := s.eps_zero
  temp := s.eps
  temp_pos := s.eps_pos
  temp_le _ := le_rfl

/-- A family of thermal prices, possibly at lower temperature
and/or after reindexing. -/
structure Model (s : Season ι) where
  κ : Type
  W : Env κ
  ix : κ → ι
  eps (j) : W.eps j = s.eps (ix j)
  side (j) : W.side j = s.side (ix j)
  follows : Tendsto ix W.U s.U

namespace Season
variable (s : Season ι)

/-- Model at full temperature and without change of index. -/
@[implicit_reducible] def live (p : ∀ i, ThermalPrice.Thermal (s.eps i)) : Model s where
  κ := ι
  W := {
    toPace := s.toPace
    t := s.eps
    price := p
    side := s.side
    t_le := fun _ => le_rfl }
  ix := id
  eps _ := rfl
  side _ := rfl
  follows := tendsto_id

end Season

variable {s : Season ι}

namespace Model
variable (m : Model s)

/-- Reindex a register. -/
abbrev post (X : ThermalReg s.thermalScale) : ThermalReg m.W.thermalScale where
  idx j := X (m.ix j)

theorem mild {f : ι → ℝ} (h : s.Mild f) : m.W.Mild (fun j => f (m.ix j)) := by
  intro r hr c hc
  simp_rw [m.eps]
  exact m.follows.eventually (h r hr c hc)

theorem mild_div {f : ι → ℝ} (h : s.Mild (fun i => f i / s.eps i)) :
    m.W.Mild (fun j => f (m.ix j) / m.W.eps j) := by
  simp_rw [m.eps]
  exact m.mild h

theorem hasRate {X : ThermalReg s.thermalScale} {c : ℝ} (h : X.HasRate c) : (m.post X).HasRate c := by
  change Tendsto (fun j => m.W.eps j ^ 2 * Real.log _) _ _
  simp_rw [m.eps]
  exact Tendsto.comp h m.follows

theorem warm {X : ThermalReg s.thermalScale} (h : X.Warm) : (m.post X).Warm :=
  (m.hasRate h.hasRate).warm fun _ => h.dyadic _

theorem post_rate {X : ThermalReg s.thermalScale} (h : X.Warm) : (m.post X).rate = X.rate :=
  (m.hasRate h.hasRate).rate

end Model

/-- Tile family obeying radius bound. -/
structure Series (s : Season ι) (X : ThermalReg s.thermalScale) where
  tile : ∀ i, Tile (X i)
  rad : s.Mild (fun i => (tile i).rad / s.eps i)

variable {X Y : ThermalReg s.thermalScale}

namespace Series
variable (a : Series s X)

lemma ext' {a b : Series s X} (h : ∀ i, a.tile i = b.tile i) : a = b := by
  cases a; cases b; congr; exact funext h

@[implicit_reducible] def rep (m : Model s) : Rep m.W (m.post X).bulk (m.post X) :=
  .ofGen _ (fun j => (a.tile (m.ix j)).player (m.W.t j))
    (by simpa [div_self ((m.post X).dim_pos _).ne'] using m.W.mild_const 1)
    (m.mild_div a.rad)

def lat (m : Model s) : Floor m.W (m.post X) := (a.rep m).lat

@[implicit_reducible] def relabel (e : ∀ i, X i ≃ Y i) : Series s Y :=
  ⟨fun i => (a.tile i).rows (e i).symm, a.rad⟩

@[implicit_reducible] def wing (c : ∀ i, Config (X i)) : Series s X :=
  ⟨fun i => (a.tile i).wing (c i), a.rad⟩

@[implicit_reducible] def prod (b : Series s Y) : Series s (X ◇ Y) :=
  ⟨fun i => (a.tile i).prod (b.tile i), by
    refine (a.rad.max b.rad).of_le (fun i => ?_)
    rw [max_div_div_right (s.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (s.eps_pos i).le⟩

@[implicit_reducible] def wire (X : ThermalReg s.thermalScale) (a : ℝ) : Series s X :=
  ⟨fun i => Tile.wire (X i) (a * s.eps i), by
    refine (s.mild_const |a|).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    apply (PortLayout.rad_atom_le ..).trans
    rw [abs_mul, abs_of_pos (s.eps_pos i)]⟩

@[implicit_reducible] def signed (c : ∀ i, Config (X i)) (a b : ℝ) : Series s X :=
  ⟨fun i => Tile.signed (c i) (a * s.eps i) (b * s.eps i), by
    refine (s.mild_const (max |a| |b|)).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    rw [max_mul_of_nonneg _ _ (s.eps_pos i).le]
    unfold Tile.signed
    split
    · apply (PortLayout.rad_prod_le ..).trans
      apply max_le_max
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]
    · rw [max_comm]
      apply (PortLayout.rad_prod_le ..).trans
      apply max_le_max
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]⟩

end Series

open ShiftedLattice
section
variable [Sound]

/-- Qualification: signed templates land in the metric component.
This is checked first in cold models (via interpolation between
wires), then in warm models by contraction of calls. -/
structure Model.OK (m : Model s) : Prop where
  signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) :
    Same (origin m.W (m.post X)) ((Series.signed c a b).lat m)

structure Series.Safe (a : Series s X) : Prop where
  gem (i) : (a.tile i).Gem
  same (m : Model s) (hm : m.OK) : Same (origin m.W (m.post X)) (a.lat m)

/-- Tile families of good arithmetic behavior,
landing in the metric component in every qualified model. -/
structure Figure (s : Season ι) (X : ThermalReg s.thermalScale) extends Series s X where
  safe : toSeries.Safe

namespace Figure

variable (a : Figure s X)

lemma gem (i) : (a.tile i).Gem := a.safe.gem i

open Classical in
/-- Realization as a point of the space. Default value if not a
qualified model. -/
def pt (m : Model s) : Presentation.Space m.W (m.post X) :=
  if hm : m.OK then ⟨a.lat m, a.safe.same m hm⟩ else spaceO _ _

theorem val_pt (m : Model s) (hm : m.OK) : (a.pt m).val = a.lat m := by
  rw [pt, dite_eq_left hm]

lemma ext' {a b : Figure s X} (h : ∀ i, a.tile i = b.tile i) : a = b := by
  cases a; cases b; congr; exact Series.ext' h

end Figure

structure FramesAt (s : Season ι) : Prop where
  relabel {X Y : ThermalReg s.thermalScale} (a : Figure s X) (e : ∀ i, X i ≃ (Y : ThermalReg s.thermalScale) i) :
    (a.relabel e).Safe
  prod {X Y : ThermalReg s.thermalScale} (a : Figure s X) (b : Figure s Y) : (a.prod b.toSeries).Safe
  wing {X : ThermalReg s.thermalScale} (a : Figure s X) (c : ∀ i, Config (X i)) : (a.wing c).Safe
  wire {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ) : (Series.wire X a).Safe
  signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) :
    (Series.signed c a b).Safe

end

/-- Closure laws for figures. -/
class Frames : Prop where
  holds [Sound] {ι : Type} (s : Season ι) : FramesAt s

variable [Sound] [Frames]

namespace Figure

@[implicit_reducible] def relabel (a : Figure s X) (e : ∀ i, X i ≃ Y i) : Figure s Y :=
  ⟨_, (Frames.holds s).relabel a e⟩

@[implicit_reducible] def prod (a : Figure s X) (b : Figure s Y) : Figure s (X ◇ Y) :=
  ⟨_, (Frames.holds s).prod a b⟩

@[implicit_reducible] def wing (a : Figure s X) (c : ∀ i, Config (X i)) : Figure s X :=
  ⟨_, (Frames.holds s).wing a c⟩

@[implicit_reducible] def wire (hX : X.Warm) (a : ℝ) : Figure s X :=
  ⟨_, (Frames.holds s).wire hX a⟩

@[implicit_reducible] def signed (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) : Figure s X :=
  ⟨_, (Frames.holds s).signed hX c a b⟩

@[implicit_reducible] def west (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b u v : ℝ) : Figure s (X ◇ X) :=
  (signed hX c a u).prod (signed hX c b v)

@[implicit_reducible] def east (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b u v : ℝ) : Figure s (X ◇ X) :=
  (west hX c a b v u).relabel (fun i => (c i).shear)

end Figure
