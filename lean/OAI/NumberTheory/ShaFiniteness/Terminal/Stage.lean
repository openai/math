module

public import OAI.NumberTheory.ShaFiniteness.Flags.Ch
public import OAI.NumberTheory.ShaFiniteness.Terminal.Link

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable {n k : ℕ}

/- These three constants needn't vary, since we're targeting a contradiction. -/

def cutoff : ℝ := 1e90

def width : ℝ := cutoff + cutoff

def tail : ℝ := 1 / 1e80

lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
lemma width_pos : 0 < width := add_pos cutoff_pos cutoff_pos
lemma tail_pos : 0 < tail := by norm_num [tail]

/-- Relative clipping. -/
def trim {X : Type*} [Flags X] (prefixFlag x : X) : X :=
  x ⊓ shift prefixFlag cutoff ⊔ shift prefixFlag (-cutoff)


abbrev Step (n k : ℕ) := Fin n × Fin k

/-- false: left; true: right -/
def side (i : Fin k) (b : Bool) : Fin (k+1) :=
  if b then i.succ else i.castSucc

@[simp] lemma side_false (i : Fin k) : side i false = i.castSucc := rfl
@[simp] lemma side_true (i : Fin k) : side i true = i.succ := rfl

abbrev Moves (n k : ℕ) := Step n k → Bool → Set Gate

variable [FlagTheory.{u}] {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}

def Invariant (m : Meter (F L)) (moves : Moves n k) (x : F L) : Prop :=
  ∀ step b, ∀ g ∈ moves step b, m.act g x = x

/-- Reading schedule with signal S. A block of k switches allows a
renewal. Gate substitutions take the two readings of the step to a
common reading, fixing a prefix A. -/
structure Schedule (m : Meter (F L)) (moves : Moves n k) (S : F L) where
  T : Fin (n+1) → F L
  D : Fin n → Fin (k+1) → F L
  A : Fin n → F L
  ch_S : m.Ch univ S
  ch_D (j i) : m.Ch univ (D j i)
  start (j : Fin n) : D j 0 = T j.castSucc
  renew (j : Fin n) : cadd (D j (Fin.last k)) S = T j.succ
  span : dist (T (Fin.last n)) (T 0) ≤ √n
  tail_le (j i) : dist (D j i) (trim (A j) (D j i)) ≤ tail
  exists_move (j i b) : (moves (j,i) b).Nonempty
  step_D (j i b g) : g ∈ moves (j,i) b → m.act g (D j (side i b)) = D j i.castSucc

  step_A (j i b g) : g ∈ moves (j,i) b → m.act g (A j) = A j

/-- Projection of cuts to a tape of width d. -/
structure Projection (m : Meter (F L)) (moves : Moves n k) (M : Type u) [RankLat M] (d : ℝ) where
  read : L → M
  grade : Grade d read
  add {x y} : m.Ch univ x → m.Ch univ y →
    pushF read (cadd x y) = cadd (pushF read x) (pushF read y)
  gate (g x y) :
    pair (pushF read (m.act g x)) (pushF read (m.act g y)) =
      pair (pushF read x) (pushF read y)
  dom : Set M
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  mem (a) : read a ∈ dom
  link (step : Step n k) (b : Bool) : Link dom
  free (step b) {a c} :
    (∀ g ∈ moves step b, m.action g a = c) →
    (link step b).Free (read a) (read c)

variable {moves : Moves n k} {d : ℝ}

namespace Projection
variable (p : Projection m moves M d)

abbrev showFlag : F L → F M := pushF p.read

/-- Signal credit minus test costs. -/
def merit (S : F L) (x : F M) (y : Step n k → F M) : ℝ :=
  n * pair x (p.showFlag S) -
    width * ∑ step, ∑ b, (p.link step b).cost x (y step)


/-- Existence of a witness near H, with a given merit. -/
def Carries (S : F L) (H : F M) (r value : ℝ) : Prop :=
  ∃ x y, SimpleOn p.dom x ∧ (∀ step, SimpleOn p.dom (y step)) ∧
    dist x H ≤ r ∧ value ≤ p.merit S x y

end Projection
end Terminal
end OAI.NumberTheory.ShaFiniteness
