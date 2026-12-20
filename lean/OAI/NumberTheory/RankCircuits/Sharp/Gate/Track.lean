module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Rates

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Stage

variable {K : Type} [Field K]

/-- Stable ideal for positive-slice comparisons. -/
structure Hue (R : Stage K) where
  ink : R.Port
  all : ink.All
  ideal : ink.Ideal

namespace Hue

variable {R : Stage K}

def zero (R : Stage K) : R.Hue := ⟨⊥,Port.bot_all,Port.bot_ideal⟩

/-- Equivalence on positive slices. -/
def Like (h : R.Hue) (x y : R.A) := h.ink.On (x-y)

namespace Like

variable {h : R.Hue} {x y z x' y' : R.A}

lemma refl (x) : h.Like x x := by rw [Like,sub_self]; exact .zero

lemma symm (p : h.Like x y) : h.Like y x := by
  rw [Like,← neg_sub]
  exact Port.On.neg p

lemma trans (p : h.Like x y) (q : h.Like y z) : h.Like x z := by
  rw [Like,← sub_add_sub_cancel _ y]
  exact Port.On.add p q

lemma add (p : h.Like x x') (q : h.Like y y') : h.Like (x+y) (x'+y') := by
  rw [Like,add_sub_add_comm]
  exact Port.On.add p q

lemma sub (p : h.Like x x') (q : h.Like y y') : h.Like (x-y) (x'-y') := by
  rw [Like,sub_sub_sub_comm]
  exact Port.On.sub p q

lemma smul (p : h.Like x y) (s : K) : h.Like (s • x) (s • y) := by
  rw [Like, ← smul_sub]
  exact Port.On.smul p h.ideal.scalar _

lemma sum {I : Type*} {x y : I → R.A} {s : Finset I} (p : ∀ i ∈ s, h.Like (x i) (y i)) :
    h.Like (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  rw [Like, ← Finset.sum_sub_distrib]
  exact Port.On.sum p

lemma ink (p : h.Like x y) (hy : h.ink.On y) : h.ink.On x := by
  simpa only [sub_add_cancel] using Port.On.add p hy

lemma dif (p : h.Like x y) (u : R.Point) : h.ink (u.e x - u.e y) := by
  rw [← map_sub]
  exact p u

end Like
end Hue

/-- A rule for tracking products according to token count and rate.
E.g., for tags count tokens; for cold depth deduct from baseline
depth (proportional to rate) a discount times tokens. -/
structure Track (R : Stage K) where
  port : ℕ → ℝ → R.Port
  free (x) : port 0 0 x
  all k r : (port k r).All
  scalar k r : (port k r).Scalar
  prod j k a b : (port j a).Product (port k b) (port (j+k) (a+b))

namespace Track

open Real

variable {R : Stage K} {T : R.Track}

/-- Tracking at positive slices. -/
def On (T : R.Track) (k : ℕ) (x : R.A) :=
  ∀ p : R.Point, T.port k p.r (p.e x)

/-- Tracking at a log-rate with precision window. -/
def Window (T : R.Track) (k : ℕ) (z ε : ℝ) (x : R.A) :=
  ∀ p : R.Point, |log p.r - z| ≤ ε → T.port k p.r (p.e x)

variable {k : ℕ} {z ε δ : ℝ} {x y : R.A}

lemma prod_eq (T : R.Track) {j k m : ℕ} {a b r : ℝ} (e : j+k=m) (g : a+b=r) :
    (T.port j a).Product (T.port k b) (T.port m r) := by
  rw [← e, ← g]; exact T.prod _ _ _ _

lemma On.window (h : T.On k x) : T.Window k z ε x := fun p _ => h p

namespace Window

lemma shrink (h : T.Window k z ε x) (e : δ ≤ ε) : T.Window k z δ x :=
  fun p g => h p (g.trans e)

lemma smul (h : T.Window k z ε x) (a : K) : T.Window k z ε (a • x) := by
  intro p g; rw [map_smul]; exact T.scalar _ _ (h p g) a

lemma one : T.Window k z ε 1 := by
  intro p _; rw [p.one]; exact Port.zero _

lemma add (h : T.Window k z ε x) (h' : T.Window k z ε y) : T.Window k z ε (x+y) := by
  intro p g; rw [map_add]; exact (h p g).add (h' p g)

lemma sub (h : T.Window k z ε x) (h' : T.Window k z ε y) : T.Window k z ε (x-y) := by
  intro p g; rw [map_sub]; exact (h p g).sub (h' p g)

lemma sum {I : Type*} {x : I → R.A} {s : Finset I}
    (h : ∀ i ∈ s, T.Window k z ε (x i)) : T.Window k z ε (∑ i ∈ s, x i) := by
  intro p g; rw [map_sum]; exact Port.sum _ (fun i hi => h i hi p g)

end Window

end Track
end Stage

end OAI.NumberTheory.RankCircuits.Sharp
