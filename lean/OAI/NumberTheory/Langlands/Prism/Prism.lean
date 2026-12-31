module

public import OAI.NumberTheory.Langlands.BTWin.Window
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Prisms: specializing flags to BT space

A `Prism L o` is the prescription, at each width, of indicator
specializations (rectangles) in the BT window based at `o`. The
resulting specialization `R.send` from score cone to BT space

* is monotone and shift-respecting,
* preserves radial laws,
* contracts pairwise gaps and d₂.

In particular nonnegative dilates go to a ray from `o`.

Applications include P1 `calculus:specialize`, specialization at
an arithmetic place (the `R_v` there is `R.send`). Here we use total
units, allow a basepoint parameter to facilitate base changes, and
need no metric space or CAT structures to state the definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

structure Prism (L : Type*) [CompleteLattice L] [Ranked L] (o : X) where
  rect (w : PosReal) : L → BTWin o w
  rect_mono (w : PosReal) : Monotone (rect w)
  rk_rect (w : PosReal) (u : L) : rk (rect w u) = rk u
  layer_rect {w a v} (h : Fits w a v) (u : L) :
    BTWin.layer a v (rect w u) = rect v u
  mass : BT.mass X = rk (⊤ : L)

attribute [simp] Prism.rk_rect

namespace Prism

variable {L : Type*} [CompleteLattice L] [Ranked L] {o : X} (R : Prism L o)


/-- Rectangle on [a,b], as a point of X. Returns the left endpoint if b<a. -/
def strip (a b : ℝ) (u : L) : X :=
  if h : 0 < b - a then shift (R.rect ⟨_, h⟩ u).val.val a else shift o a

/-- For each starting depth a, the part of x above a is the join
of rectangles [a,b] labeled by F's level at b. -/
def Sends (F : Score L) (x : X) : Prop :=
  ∀ a, IsLUB (Set.range fun b => R.strip a b (F.ge b)) (x ⊔ shift o a)

/-- Image of a score. For X rank-complete, satisfies Sends on bounded inputs;
for X complete metric, on all square integrable inputs. -/
def send (F : Score L) : X :=
  let _ : Nonempty X := ⟨o⟩
  Classical.epsilon (R.Sends F)

/-- Negative Busemann charge for the image direction, normalized at o. -/
def J (F : Score L) (z : X) : ℝ :=
  Filter.limUnder Filter.atTop fun s =>
    (s ^ 2 * F.d2 0 ^ 2 - d₂ (R.send (F.scale s)) z ^ 2) / (2 * s)

end OAI.NumberTheory.Langlands.Prism
