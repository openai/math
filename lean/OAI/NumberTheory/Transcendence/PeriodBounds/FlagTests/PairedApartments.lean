module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Energy
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Wall

/-!
# Single and pair decks

The crossed pair reads bottoms x,y and tops x−y,y.
We exhibit the three possible plans:

* west, tops increasing, read x,y;
* east, tops decreasing and bottoms increasing, read x,x−y;
* north, bottoms decreasing, read x−y,y.

So this is cleared even beyond the domain in Compass.Tent.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Circuit GHZ.Apartment

section
variable {X Y : Type} {n : ℕ} {g : AddCommGroup X} {k : AddCommGroup Y}

-- The plan just reading one of the two bases.
def Chart.bottom (c : Chart g k n) : Plan g k n :=
  ⟨c.B, .refl _, .refl _⟩

def Chart.top (c : Chart g k n) : Plan g k n :=
  ⟨c.T, .refl _, .refl _⟩

lemma Chart.fit_aligned {c : Chart g k n} (e : c.B = c.T) (p) :
    c.Fits p c.bottom := by
  refine ⟨fun i _ h => h i le_rfl, fun i _ h => ?_⟩
  rw [← e] at h
  exact h i le_rfl

lemma Chart.clear_aligned {c : Chart g k n} (e : c.B = c.T) :
    c.Clear :=
  fun p => ⟨_,fit_aligned e p⟩

namespace Cross
variable (g)

def one : Chart g g 1 :=
  let L := (AddEquiv.funUnique (Fin 1) X).symm
  ⟨L,L⟩

def coord (g : AddCommGroup X) : (X × X) ≃+ (Fin 2 → X) :=
  -- cf. Conjecture.ElRet.Glow
  (LinearEquiv.finTwoArrow ℤ X).symm.toAddEquiv

def two : Chart g (prodAdd g g) 2 :=
  ⟨coord g,coord g⟩

def toTop (g : AddCommGroup X) : X × X ≃+ X × X where
  toFun p := (p.1-p.2,p.2)
  invFun p := (p.1+p.2,p.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := Prod.ext (add_sub_add_comm ..) rfl

def toEast (g : AddCommGroup X) : X × X ≃+ X × X :=
  { skew g with map_add' := fun _ _ => Prod.ext rfl (add_sub_add_comm ..) }

def cross : Chart g (prodAdd g g) 2 :=
  ⟨coord g,(toTop g).trans (coord g)⟩

def east : Plan g (prodAdd g g) 2 :=
  ⟨(toEast g).trans (coord g),.refl _, Fin.revPerm⟩

variable {g}

lemma west {p : Pos 2} (h : p.2 0 ≤ p.2 1) :
    (cross g).Fits p (cross g).bottom := by
  refine ⟨fun i _ k => k i le_rfl, ?_⟩
  rintro i ⟨x,y⟩ k
  fin_cases i
  · have e : x - y = 0 := k 0 le_rfl
    exact (sub_eq_zero.mp e).trans (k 1 h)
  · exact k 1 le_rfl

lemma north {p : Pos 2} (h : p.1 1 ≤ p.1 0) :
    (cross g).Fits p (cross g).top := by
  refine ⟨?_, fun i _ k => k i le_rfl⟩
  rintro i ⟨x,y⟩ k
  fin_cases i
  · change x - y = 0
    exact sub_eq_zero.mpr ((k 0 le_rfl).trans (k 1 h).symm)
  · exact k 1 le_rfl

lemma turn {p : Pos 2} (b : p.1 0 ≤ p.1 1) (t : p.2 1 ≤ p.2 0) :
    (cross g).Fits p (east g) := by
  constructor
  · rintro i ⟨x,y⟩ k
    fin_cases i
    · exact k 0 le_rfl
    · change x - y = 0
      exact sub_eq_zero.mpr ((k 0 b).trans (k 1 le_rfl).symm)
  · rintro i ⟨x,y⟩ k
    fin_cases i
    · have e : x - y = 0 := k 0 t
      exact (sub_eq_zero.mp e).trans (k 1 le_rfl)
    · exact k 0 le_rfl

lemma clear : (cross g).Clear := by
  intro p
  rcases le_total (p.2 0) (p.2 1) with h|h
  · exact ⟨_,west h⟩
  rcases le_total (p.1 1) (p.1 0) with k|k
  · exact ⟨_,north k⟩
  exact ⟨_,turn k h⟩

end Cross
end

abbrev onePos (x : Duo) : Pos 1 := (fun _ => x.1, fun _ => x.2)

lemma one_energy (c : ℝ) (x y : Duo) :
    energy c (onePos x - onePos y) = c/2 * (x.1-y.1)^2 + c/2 * (x.2-y.2)^2 := by
  simp [energy,mul_add]

variable {ι : Type} {m : ValuedScale ι}

abbrev oneCourse (b t : Drop m) : Course m 1 where
  seq i := onePos (b.seq i,t.seq i)
  cap := Course.cap_of_tends ((tendsto_pi_nhds.mpr fun _ => b.tends).prodMk_nhds
    (tendsto_pi_nhds.mpr fun _ => t.tends))

lemma one_lim (b t : Drop m) :
    (oneCourse b t).lim = onePos (b.lim,t.lim) :=
  Course.eq_lim _ ((tendsto_pi_nhds.mpr fun _ => b.tends).prodMk_nhds
    (tendsto_pi_nhds.mpr fun _ => t.tends))

def twoPos (x : Four) : Pos 2 := (![x.1.1,x.2.1],![x.1.2,x.2.2])

lemma two_blend (x y : Four) (t) :
    twoPos (blend x y t) = blend (twoPos x) (twoPos y) t := by
  ext i <;> fin_cases i <;> rfl

lemma two_energy (c : ℝ) (x y : Four) :
    energy c (twoPos x - twoPos y) =
      energy c (onePos x.1 - onePos y.1) + energy c (onePos x.2 - onePos y.2) := by
  simp [energy,twoPos,Fin.sum_univ_two,mul_add]

namespace Deck
variable (X : Safe m) (g : ∀ i, AddCommGroup (X i))

def one : Deck X X 1 :=
  ⟨g,g,fun i => Cross.one (g i), fun _ => Chart.clear_aligned rfl⟩

def two : Deck X (X ◇ X) 2 :=
  ⟨g,fun i => prodAdd (g i) (g i),fun i => Cross.two (g i),fun _ => Chart.clear_aligned rfl⟩

def cross : Deck X (X ◇ X) 2 :=
  ⟨g,fun i => prodAdd (g i) (g i),fun i => Cross.cross (g i),fun _ => Cross.clear⟩

def Played {X Y : Safe m} {n : ℕ} (d : Deck X Y n) (p : Course m n) (z : Track Y) : Prop :=
  ∃ e : d.Pick p, e.track = z

lemma played {X Y : Safe m} {n : ℕ} (d : Deck X Y n) (p : Course m n) :
    d.Played p (d.play p) :=
  ⟨_,rfl⟩

abbrev solo (x : Duo) : Track X :=
  pennant X g (.fixed x.1) (.fixed x.2)

abbrev duo (x : Four) : Track (X ◇ X) :=
  (solo X g x.1).prod (solo X g x.2)

lemma plays_one (b t : Drop m) :
    (one X g).Played (oneCourse b t) (pennant X g b t) :=
  ⟨⟨fun i => (Cross.one (g i)).bottom, fun _ => Chart.fit_aligned rfl _⟩, rfl⟩

lemma plays_solo (x : Duo) :
    (one X g).Played (.fixed (onePos x)) (solo X g x) :=
  plays_one X g (.fixed _) (.fixed _)

lemma plays_duo (x : Four) :
    (two X g).Played (.fixed (twoPos x)) (duo X g x) :=
  ⟨⟨fun i => (Cross.two (g i)).bottom, fun _ => Chart.fit_aligned rfl _⟩, rfl⟩

lemma plays_west {x : Four} (h : x.1.2 ≤ x.2.2) :
    (cross X g).Played (.fixed (twoPos x)) (duo X g x) :=
  ⟨⟨fun i => (Cross.cross (g i)).bottom, fun _ => Cross.west h⟩, rfl⟩

lemma plays_east {x : Four} (d : x ∈ domain) (h : x.2.2 ≤ x.1.2) :
    (cross X g).Played (.fixed (twoPos x))
      ((duo X g (turn x)).relabel (fun i => skew (g i))) :=
  ⟨⟨fun i => Cross.east (g i), fun _ => Cross.turn d h⟩, rfl⟩

lemma plays_north {x : Four} (d : x.2.1 ≤ x.1.1) :
    (cross X g).Played (.fixed (twoPos x))
      ((duo X g x).relabel (fun i => (Cross.toTop (g i)).symm.toEquiv)) :=
  ⟨⟨fun i => (Cross.cross (g i)).top, fun _ => Cross.north d⟩, rfl⟩

end Deck
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
