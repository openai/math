module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Form

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Line

/-- Choice of orientation. -/
def turn (l : Line) : Bool → Line
  | false => l
  | true => -l

@[simp] lemma turn_false (l) : turn l false = l := rfl
@[simp] lemma turn_true (l) : turn l true = -l := rfl

@[simp] lemma axis_turn (l k) : (turn l k).axis = l.axis := by cases k <;> rfl

/-- Line through other two rays than the first; oriented by a boolean. -/
def other (l : Line) : Line :=
  ⟨l.axis, l.fst+1, l.fst+2, (by
    have : ∀ r : Fin 3, r+1 ≠ r+2 := by decide
    exact this _)⟩

def away (l : Line) := l.other.turn

lemma away_ne (l : Line) (k) : l.fst ≠ (l.away k).fst := by
  have : ∀ r : Fin 3, r ≠ r+1 ∧ r ≠ r+2 := by decide
  cases k
  · exact (this l.fst).1
  · exact (this l.fst).2

def meet (l : Line) (k : Bool) : Line :=
  ⟨l.axis, l.fst, (l.away k).fst, l.away_ne k⟩

@[simp] lemma axis_other (l) : (other l).axis = l.axis := rfl
@[simp] lemma axis_away (l k) : (away l k).axis = l.axis := by simp [away]
@[simp] lemma axis_meet (l k) : (meet l k).axis = l.axis := rfl

lemma fork_meet (l : Line) (k) : l.Fork (l.meet k) := ⟨rfl,rfl⟩

lemma fork_away (l k) : (away l k).Fork (-meet l k) := ⟨axis_away l k,rfl⟩

end Line

namespace Stage

variable {K : Type} [Field K] {R : Stage K} {x y : R.A} {i : R.I}
         {a b c r s t : ℝ} {l m : Line} {P : R.Port}

/-- A lower bound on slope, at positive rates. -/
def Slope (R : Stage K) (l : Line) (a : ℝ) (x : R.A) :=
  ∀ p : R.Point, R.Mark l (a*p.r) (p.e x)

/-- No nonzero marker at zero rate. -/
def Rooted (R : Stage K) (x : R.A) :=
  ∀ i, R.At i 0 → ∀ l, R.Mark l 0 (R.slice i x)

lemma Slope.slice (h : R.Slope l a x) (hx : R.Rooted x)
    (hi : R.At i r) (hr : 0 ≤ r) : R.Mark l (a*r) (R.slice i x) := by
  rcases hr.eq_or_lt with e|e
  · subst r; rw [mul_zero]; exact hx i hi l
  · exact h ⟨i,r,e,hi⟩

namespace Slope

lemma lower (h : R.Slope l b x) (e : a ≤ b) : R.Slope l a x :=
  fun p => (h p).lower (mul_le_mul_of_nonneg_right e p.pos.le)

lemma fork (h : R.Slope l a x) (e : l.Fork m) : R.Slope m a x :=
  fun p => (h p).fork e

lemma zero : R.Slope l a 0 := by
  intro p; rw [map_zero]; exact Port.zero _

lemma add (h : R.Slope l a x) (g : R.Slope l a y) : R.Slope l a (x+y) := by
  intro p; rw [map_add]; exact (h p).add (g p)

lemma sub (h : R.Slope l a x) (g : R.Slope l a y) : R.Slope l a (x-y) := by
  intro p; rw [map_sub]; exact (h p).sub (g p)

lemma high_eq (h : R.Slope l a x) (e : t < a) (p : R.Point) :
    R.high l t (p.e x) = p.e x :=
  (p.loc x).high_eq (h p) (by cash [p.pos])

lemma high_zero (h : R.Slope (-l) a x) (e : -a < t) (p : R.Point) :
    R.high l t (p.e x) = 0 :=
  (p.loc x).high_zero (h p) (by cash [p.pos])

end Slope

/-- Cut to a box of slopes. -/
def box (R : Stage K) (l : Line) (a b : ℝ) :=
  (R.high l a - R.high l b : R.A →ₗ[K] R.A)

lemma blade_box (hl : l.axis = spindle) (a b) : R.Blade (R.box l a b) :=
  (Blade.high hl a).minus (Blade.high hl b)

lemma lin_box (l a b) : R.Lin (R.box l a b) :=
  (Lin.high l a).minus (Lin.high l b)

lemma box_def : R.box l a b x = R.high l a x - R.high l b x := rfl

lemma box_flip (R : Stage K) (l a b x) :
    R.box l a b x = R.box (-l) (-b) (-a) x := by
  rw [box_def,box_def,sub_eq_sub_iff_add_eq_add]
  rw [R.high_split, add_comm, R.high_split]

lemma Port.ok.box (h : P x) (hs : P.Safe l) (a b) : P (R.box l a b x) :=
  (h.high hs a).sub (h.high hs b)

lemma Rate.box (h : R.Rate r x) (l a b) : R.Rate r (R.box l a b x) :=
  ⟨h.ge.box (ge_all l) _ _,h.le.box (le_all l) _ _⟩

lemma Rate.box_lo (h : R.Rate r x) (hr : 0 ≤ r) (e : a ≤ b) (l) :
    R.Mark l (a*r) (R.box l a b x) :=
  (h.mark_high l a).sub ((h.mark_high l b).lower (by cash))

lemma Rate.box_hi (h : R.Rate r x) (hr : 0 ≤ r) (e : a ≤ b) (l) :
    R.Mark (-l) (-b*r) (R.box l a b x) := by
  rw [box_flip]
  exact h.box_lo hr (neg_le_neg e) _

/-- Output y calculated slice-wise from x at positive rates. -/
def Matches (R : Stage K) (f : R.A → R.A) (x y : R.A) :=
  ∀ p : R.Point, p.e y = f (p.e x)

namespace Matches

variable {f g : R.A → R.A} {z : R.A}

lemma trans (h : R.Matches f x y) (g' : R.Matches g y z) :
    R.Matches (fun x => g (f x)) x z :=
  fun p => (g' p).trans (congrArg _ (h p))

lemma slope (h : R.Matches (R.high l a) x y) : R.Slope l a y :=
  fun p => (h p).symm ▸ (p.loc x).mark_high _ _

lemma low (h : R.Matches (R.box l a b) x y) (e : a ≤ b) : R.Slope l a y :=
  fun p => (h p).symm ▸ (p.loc x).box_lo p.pos.le e l


lemma upper (h : R.Matches (R.box l a b) x y) (e : a ≤ b) : R.Slope (-l) (-b) y :=
  fun p => (h p).symm ▸ (p.loc x).box_hi p.pos.le e l

lemma diff (h : R.Matches (R.high l a) x y) (h' : R.Matches (R.high l b) x z) :
    R.Matches (R.box l a b) x (y-z) := by
  intro p; rw [map_sub,h p,h' p,box_def]

end Matches

lemma Slope.all (h : R.Slope l a x) (e : t < a) :
    R.Matches (R.high l t) x x :=
  fun p => (h.high_eq e p).symm

lemma Slope.none (h : R.Slope (-l) a x) (e : -a < t) :
    R.Matches (R.high l t) x 0 := by
  intro p; rw [map_zero,h.high_zero e p]

/-- Split realizes the tilted cut. -/
lemma matches_split (hx : R.Slope l a x) (hy : R.Slope (-l) b y)
    (h : t < a) (h' : -b < t) : R.Matches (R.high l t) (x+y) x := by
  intro p; rw [map_add,map_add,hx.high_eq h, hy.high_zero h',add_zero]

end Stage

end OAI.NumberTheory.RankCircuits.Sharp
