module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PairedApartments
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TrackMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.DiagonalPropagation

/-!
# Measuring tents

We set up the geometry of a screen's apartments. Adapts
Conjecture.Template.Compass.Survey. Here over all decks.

* `Floor` for basic properties (component membership,
  independence of plan etc).
* `Spring` (at one warm width and group) from `Light` (all apartments
  contractive); allows use of the diagonal splicing lemma.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen

open OAI.NumberTheory.Transcendence.Schanuel GHZ.Apartment Deck Circuit

variable [OperatorBounds] {ι : Type} {m : ValuedScale ι}
variable (s : Screen m) {X Y : Safe m} {n : ℕ}

-- The squared Euclidean model cost.
def planForm (n : ℕ) (c : ℝ) : Form (Pos n) where
  d x y := energy c (x-y)
  self x := by rw [sub_self, energy_zero]
  symm x y := by
    rw [← neg_sub, ← neg_one_smul ℝ (_ - _), energy_smul]
    ring
  chord a b t x := by
    simp only [energy,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [blend]
    ring

abbrev clock (d : Deck X Y n) (p : Pos n) :=
  s.view (d.play (.fixed p))

lemma view_eq {x y : Track X} (e : s.display x = s.display y) :
    s.view x = s.view y := by
  by_cases h : s.InFrame x
  · exact (h.eq (by rwa [InFrame, ← e])).mp e
  · have k : ¬ s.InFrame y := by rwa [InFrame, ← e]
    rw [view, view, dite_eq_right h, dite_eq_right k]

structure Floor : Prop where
  armed : s.C.fire.Armed
  frame {X Y : Safe m} {n} (hX : X.Warm) {d : Deck X Y n} {p x}
    (h : d.Played p x) : s.InFrame x
  agree {X Y : Safe m} {n} (hX : X.Warm) {d : Deck X Y n} {p x}
    (h : d.Played p x) (q) (k : X.rate = 0 ∨ p.lim = q) :
    s.view x = s.clock d q

structure Light : Prop extends s.Floor where
  cheap {X Y : Safe m} {n} (hX : X.Warm) (d : Deck X Y n) :
    Cheap Set.univ (planForm n X.rate) (s.clock d)

structure Shiny : Prop extends s.Floor where
  iso {X Y : Safe m} {n} (hX : X.Warm) (d : Deck X Y n) :
    ∀ x y, Exact (planForm n X.rate) (s.clock d) x y

abbrev camp (X : Safe m) (g : ∀ i, AddCommGroup (X i)) :
    Tent (Room s.C (s.row X)) (Room s.C (s.row (X ◇ X))) where
  rate := X.rate
  single x := s.view (solo X g x)
  pair x := s.view (duo X g x)
  roof x := s.clock (cross X g) (twoPos x)

variable {s}
abbrev Color (X : Safe m) := ∀ i, AddCommGroup (X i)

lemma pennant_diag (g : Color X) (b : Drop m) :
    s.display (pennant X g b b) = s.display (b.wire X) := by
  rw [pennant, Track.signed_eq_curtain X _ (le_refl _)]
  exact s.display_diag ..

lemma single_diag (g : Color X) (t : ℝ) :
    (s.camp X g).single (t,t) = s.view (Track.wireAt X t) :=
  s.view_eq (pennant_diag ..)

lemma one_d (g : Color X) (x y) :
    (planForm 1 X.rate).d (onePos x) (onePos y) = (s.camp X g).area.d x y :=
  one_energy ..

lemma two_d (g : Color X) (x y) :
    (planForm 2 X.rate).d (twoPos x) (twoPos y) = (s.camp X g).volume.d x y :=
  (two_energy ..).trans (congrArg₂ _ (one_energy ..) (one_energy ..))

namespace Floor
variable (f : s.Floor) (hx : X.Warm)
include f hx

lemma fixed {d : Deck X Y n} {p : Pos n} {x} (h : d.Played (.fixed p) x) :
    s.view x = s.clock d p :=
  f.agree hx h _ (Or.inr (Course.lim_fixed p))

variable (g : Color X)

lemma frame_solo (x) : s.InFrame (solo X g x) :=
  f.frame hx (plays_solo ..)

lemma frame_duo (x) : s.InFrame (duo X g x) :=
  f.frame hx (plays_duo ..)

lemma single (x) :
    (s.camp X g).single x = s.clock (one X g) (onePos x) :=
  f.fixed hx (plays_solo ..)

lemma pair (x) :
    (s.camp X g).pair x = s.clock (two X g) (twoPos x) :=
  f.fixed hx (plays_duo ..)

lemma view_pennant (b t : Drop m) :
    s.view (pennant X g b t) = (s.camp X g).single (b.lim,t.lim) :=
  (f.agree hx (plays_one ..) _ (Or.inr (one_lim ..))).trans
    (f.single hx g _).symm

lemma east {x : Four} (d : x ∈ domain) (h : x.2.2 ≤ x.1.2) :
    (s.camp X g).roof x =
      s.view ((duo X g (turn x)).relabel (fun i => skew (g i))) :=
  (f.fixed hx (plays_east _ _ d h)).symm

lemma pitch : Pitch (s.camp X g) where
  left _ _ _ := InFrame.dist_prod (f.frame_solo hx ..) (f.frame_solo hx ..) (f.frame_solo hx ..)
  right _ _ _ := InFrame.dist_left (f.frame_solo hx ..) (f.frame_solo hx ..) (f.frame_solo hx ..)
  reversal a b c d := by
    obtain ⟨_,l⟩ := s.has_reversal f.armed hx g
    exact (l _ _).dist (l _ _) (f.frame_solo hx g (a,b)) (f.frame_solo hx g (c,d))
  west _ _ h := (f.fixed hx (plays_west _ _ h)).symm
  west' _ h := (f.fixed hx (plays_west _ _ h)).symm
  east _ _ d e h k := by
    rw [f.east hx _ d h, f.east hx _ e k]
    exact (s.link_relabel ..).dist (s.link_relabel ..)
      (f.frame_duo hx ..) (f.frame_duo hx ..)
  north _ _ h k := by
    change dist (s.clock (cross X g) _) (s.clock _ _) = _
    rw [← f.fixed hx (plays_north _ _ h), ← f.fixed hx (plays_north _ _ k)]
    exact (s.link_relabel ..).dist (s.link_relabel ..)
      (f.frame_duo hx ..) (f.frame_duo hx ..)

end Floor

lemma Light.spring (f : s.Light) (hx : X.Warm) (g : Color X) :
    Spring (s.camp X g) where
  toPitch := f.toFloor.pitch hx g
  single _ _ ha hb := by
    rw [f.toFloor.single hx, f.toFloor.single hx, ← one_d]
    exact f.cheap hx _ trivial trivial
  pair _ _ ha hb := by
    rw [f.toFloor.pair hx, f.toFloor.pair hx, ← two_d]
    exact f.cheap hx _ trivial trivial
  roof _ _ ha hb := by
    rw [← two_d]
    exact f.cheap hx (cross X g) trivial trivial

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen
