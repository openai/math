module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Klavier

/-!
# Well gates for tie coupons

In saturation accounting (Paper 4) we often gate a tip according to
the label, using a charged well. API for combining looms with such
wells in a way that loses very little of the mass.

All caps and prices here are in parameter (vertical) units. The
corresponding actual wells have cap multiplied by ordnance depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Plaques Filter

variable {R : Roster} {S : Shape R}
variable {A : Ordnance S}

structure Album (A : Ordnance S) where
  crop : (Y : A.Rig) → Y.farm.Crop
  μ : Set A.D.D → ℝ
  /-- Records that the fee (multiplied by depth) measures the basin. -/
  tells : (Y : A.Rig) → Y.Notes → Basin A.D S → Prop
  /-- Mild physical cap through which such recordings are enabled. -/
  roof : ℝ

structure Riff (X : A.Rig) where
  length : ℕ
  coast : Fin length → S.Coast
  J : X.Chord
  damage : ℝ
  boost : ℝ
  slope : ℝ
  bound : ℝ

namespace Riff
variable {X : A.Rig} (r : Riff X)

abbrev Labels := Fin r.length → Set A.D.D

def WellRead (U : r.Labels) : Prop :=
  ∀ i, U i ∈ A.D.plaques.large ∧ Fixed (r.coast i).stab (U i)

def basin (U : r.Labels) (cap : ℝ) (i : Fin r.length) : Basin A.D S where
  y := r.coast i
  w := .const 1
  cap := A.depth * cap
  U := U i

variable (p : Album A)

def Echo (U : r.Labels) (cap : ℝ) {Y : A.Rig} (d : Y.Notes) : Prop :=
  ∃ f : Fin r.length → Y.Notes,
    (∀ i, p.tells Y (f i) (r.basin U cap i)) ∧ d = r.slope • ∑ i, f i

def waste (U : r.Labels) : ℝ :=
  r.damage * ∑ i, p.μ ((U i)ᶜ)

/-- The data when anchoring at Y, after choosing good labels. -/
structure Keys (r : Riff X) (Y : A.Rig) where
  a : X.Arrow Y
  full : Y.Fingers → ℝ
  good : Y.Fingers → ℝ

namespace Keys

variable {r} {Y : A.Rig} (k : r.Keys Y) (u : ℝ)

/-- Wide good price in till money. -/
def volume : Y.Fingers → ℝ := fun y => k.good y / u

/-- The price for cap c. -/
def turn (c : ℝ) : Y.Fingers → ℝ :=
  k.volume u ⊓ fun _ => r.slope * c / u

def Lost (y : Y.Fingers) : Prop := k.good y < k.full y

def chord := Y.hangs.comp k.a.chime

end Keys

variable {r} {Y : A.Rig}
/-- For this test price g bounded below by b, the total row mass seeing
a lost gate with wide fee at least t times its excess price is small. -/
def Keys.Ration (k : r.Keys Y) (U : r.Labels) (u : ℝ)
    (M : (Y.till u).Horizon) (g : Y.Fingers → ℝ) (b t : ℝ) : Prop :=
  ∀ᶠ (i : Y.Above) in atTop, ∀ s : Finset (p.crop i.val).ι,
    (∀ n ∈ s,
      let y := (Y.till u).look i ((p.crop i.val).row n)
      k.Lost y ∧ t * (g y - b) * u ≤ k.full y) →
    t ^ S.dim * ∑ n ∈ s, (p.crop i.val).load ((Y.till u).line M g i) n ≤ r.waste p U

variable {B I : Type*}

structure Keys.Play (k : r.Keys Y) (U : r.Labels)
    (w : Bean X.Fingers B I) (L : B → X.Chord) (H : X.Chord) : Prop where
  loud (y) : 0 ≤ k.full y
  cut (y) : k.good y = k.full y ∨ k.good y = 0
  broad (y n) : w.F.dim n = 0 → w.reach (k.a.drop y) n ≤ r.boost * k.full y
  etch {u} (pos : 0 < u) (cash : Till.Cash u) :
    w.Etched (Y.till u) k.a.drop u (fun b => k.chord (L b))
  earn {u} (pos : 0 < u) (cash : Till.Cash u) :
    (Y.till u).Gold (k.chord H) (k.volume u)
  max (y) : k.full y ≤ r.slope * r.bound
  echo {u} (pos : 0 < u) (cash : Till.Cash u) {c} (cpos : 0 < c)
      (cmax : c ≤ r.bound) (rat : Till.Cash c) :
    ∀ᶠ (i : Y.Above) in atTop, r.Echo p U c ((Y.till u).fee i (k.turn u c))
  ration {u} (pos : 0 < u) (cash : Till.Cash u)
      {M g} (admits : (Y.till u).Gold M g)
      {b} (br : Till.Cash b) (lo : ∀ y, b ≤ g y)
      {t} (tn : 0 ≤ t) (tr : Till.Cash t)
      (dom : (Y.till u).Weak (k.chord r.J - t • M)) :
    Keys.Ration p k U u M g b t

variable (r) in
structure Works (w : Bean X.Fingers B I) (L : B → X.Chord) (H : X.Chord) : Prop where
  separate : Pairwise (fun i j => (r.coast i).Apart (r.coast j))
  boost : 0 < r.boost
  slope : 0 < r.slope
  slopeCash : Till.Cash r.slope
  bound : 0 < r.bound
  cash : Till.Cash r.bound
  physical : ∃ q : ℚ, A.depth = q * Real.log R.p
  roof : A.depth * r.bound ≤ p.roof
  positive : r.J ∈ X.farm.special.gd.positive
  weak : H ∈ X.farm.special.gd.weak
  dom : r.J - H ∈ X.farm.special.gd.weak
  damage : 0 < r.damage
  keys {U} (hu : r.WellRead U) :
    ∀ᶠ (Y : A.Rig) in atTop, ∃ k : r.Keys Y, Keys.Play p k U w L H

variable {p}
variable {w : Bean X.Fingers B I} {L : B → X.Chord} {H : X.Chord} {U : r.Labels}

lemma Works.valid (h : r.Works p w L H) (hu : r.WellRead U)
    {c : ℝ} (pos : 0 < c) (rat : Till.Cash c) (i) : (r.basin U c i).Valid where
  native := .const zero_lt_one
  rat _ _ := ⟨1, (Rat.cast_one (α := ℝ)).symm⟩
  cap_pos := mul_pos A.positive pos
  cap_rat := by
    obtain ⟨q,e⟩ := h.physical
    obtain ⟨t,rfl⟩ := rat
    exact ⟨q*t, by change A.depth * _ = _; rw [Rat.cast_mul,e,mul_right_comm]⟩
  large := (hu i).1
  fixed := (hu i).2

lemma Works.mild (h : r.Works p w L H)
    {c : ℝ} (hi : c ≤ r.bound) (i) : (r.basin U c i).Mild p.roof := by
  intro _ _
  change A.depth * c * 1 ≤ p.roof
  rw [mul_one]
  exact le_trans (mul_le_mul_of_nonneg_left hi A.positive.le) h.roof

namespace Keys
variable {u : ℝ}

lemma chord_weak (k : r.Keys Y) {M} (m : M ∈ X.farm.special.gd.weak) :
    (Y.till u).Weak (k.chord M) :=
  Rig.hangs_weak (k.a.weak m)

def openArrow (k : r.Keys Y) (i : Y.Above) : X.Arrow i.val :=
  k.a.trans (i.val.prompt i.property)

lemma chord_apply (k : r.Keys Y) (L) (i) :
    k.chord L i = (k.openArrow i).chime L :=
  (k.a.chime_trans (i.val.prompt i.property) L).symm

lemma drop (k : r.Keys Y) (i) (z) :
    k.a.drop ((Y.till u).look i z) = (k.openArrow i).drop z := rfl

namespace Play

variable {k : r.Keys Y}
variable (hk : Play p k U w L H)
include hk

lemma nonneg (y) : 0 ≤ k.good y :=
  (hk.cut y).elim (fun e => e.symm ▸ hk.loud y) (fun e => le_of_eq e.symm)

lemma le (y) : k.good y ≤ k.full y :=
  (hk.cut y).elim (fun e => le_of_eq e) (fun e => by rw [e]; exact hk.loud y)

lemma top (hu : 0 < u) : k.turn u r.bound = k.volume u :=
  inf_eq_left.mpr fun y => div_le_div_of_nonneg_right ((hk.le y).trans (hk.max y)) hu.le

lemma turn_nonneg (h : r.Works p w L H) (hu : 0 < u) {c} (hc : 0 ≤ c) :
    0 ≤ k.turn u c :=
  fun y => le_min (div_nonneg (hk.nonneg y) hu.le) (div_nonneg (mul_nonneg h.slope.le hc) hu.le)

lemma gold (h : r.Works p w L H) (hv : A.Klavier)
    (pos : 0 < u) (cash : Till.Cash u) {c} (hc : Till.Cash c) :
    (Y.till u).Gold (k.chord H) (k.turn u c) := by
  have g := hv.good Y pos cash
  refine (hk.earn pos cash).inf ?_ g
  apply (g.etch_const ((h.slopeCash.mul hc).div cash)).valid.enlarge
  rw [sub_zero]
  exact k.chord_weak h.weak

end Keys.Play
end Riff

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
