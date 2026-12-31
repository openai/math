module

public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Preparation interface: a pool of positions, and a dye bath

The preparation half of the sweep/blade argument builds, at each
position, a pair of states on the leaf wire. These are *ideal*
objects, with the required metric control, but unsatisfactory
analytic or affine variation. To get the variation, start them
raw on a larger wire; for each of the pair we specify a spray of
raw states, equipped with a **wind** and a color test. The accuracy
on replacing heated by ideal includes a very strong directional
component, prompted by the need to crop on unbounded auxiliary
meters (Paper 4 `rates:poles`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Lab

/-- Interior affine motion uses a path on this larger parameter interval. -/
abbrev span : Set ℝ := Set.Icc (-1) 2

/-- Positions and their common movements.

The affine test has a common token along the whole path. The tiny
test doesn't need that. `same` encodes indiscernibility on raw inputs
(other data like correction may be different).
Height fixed throughout any one test; it can vary for the analytic
arguments. -/
structure Pool where
  X : Type
  Token : Type
  admits : X → Token → Prop
  H : X → ℝ
  same : X → X → Prop
  path : (ℝ → X) → Prop
  tiny : ℝ → X → X → Prop
  top : ℝ
  exists_pair : ∃ x k, admits x k
  pos {x} : (∃ k, admits x k) → 0 < H x
  bound {x} : (∃ k, admits x k) → H x ≤ top
  same_level {x y} : same x y → (∃ k, admits x k) ∧ (∃ k, admits y k) ∧ H y = H x
  path_level {z} : path z → ∀ u ∈ span, H (z u) = H (z 0)
  path_token {z} : path z → ∃ k, ∀ u ∈ span, admits (z u) k
  tiny_level {t x y} : tiny t x y → (∃ k, admits x k) ∧ (∃ k, admits y k) ∧ H y = H x
  tiny_range {t x y} : tiny t x y → t ∈ Set.Icc 0 1

namespace Pool

variable (P : Pool)

def active (x : P.X) : Prop := ∃ k, P.admits x k

lemma path_active {z} (hz : P.path z) {u} (hu : u ∈ span) : P.active (z u) := by
  obtain ⟨_, h⟩ := P.path_token hz
  exact ⟨_, h _ hu⟩

lemma top_pos : 0 < P.top :=
  let ⟨_, hx⟩ := P.exists_pair
  (P.pos hx).trans_le (P.bound hx)

end Pool

variable {K : LabelKit}

/-- Coloring test on families; later used to track indiscernibility,
affine and analytic variation simultaneously. -/
structure Ink (P : Pool) (G : Geo K) where
  bright {A} : (P.X → State G A) → Prop
  congr {A} {u v : P.X → State G A} :
    (∀ x, P.active x → u x = v x) → bright u → bright v
  beam {A} (b : RayBeam (State G A)) : bright (fun x => b.point (P.H x))
  gate {A B} (g : Gate A B) {u : P.X → State G A} :
    bright u → bright (fun x => push g (u x))
  pair {A B} {u : P.X → State G A} {v : P.X → State G B} :
    bright u → bright v → bright (fun x => u x ⊗ₑ v x)

structure Matched {X : Type} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
    (v : RayBeam X) (w d : ℝ) (x y : X) : Prop where
  sq : dist x y ^ 2 ≤ w * d ^ 2
  buse : |v.dir.busemann x y| ≤ w * d

variable (G : Geo K)

def stripe (A : Lab K) (c : ℝ) : RayBeam (State G A) where
  point u := anchor G A (c*u)
  variance := c^2 * rate G A
  start := by simp
  ray _ _ := by
    rw [dist_anchor,mul_pow,sq_abs,Real.sq_sqrt (rate_nonneg ..)]
    ring

def wind (A N M : Lab K) (c : ℝ) :=
  ((stripe G A c).tens (stripe G N (-c))).tens (0 : RayBeam (State G M))

variable {G} {P : Pool} {M : Lab K}

/-- Post-heat target: promote an ideal state with two spectators. -/
def promote (A N : Lab K) (T : ℝ) (x : State G M) :=
  (anchor G A T ⊗ₑ (0 : State G N)) ⊗ₑ x

structure Dyed (i : Ink P G) (c w e : ℝ) (f : P.X → State G M)
    {A N : Lab K} (u : P.X → State G ((A.prod N).prod M)) : Prop where
  bright : i.bright u
  heat {x} : P.active x →
    Matched (wind G A N M c) w (e * P.H x)
      ((wind G A N M c).dir.ray (u x) (P.H x))
      (promote A N (c * P.H x) (f x))
  tiny {t x y} : P.tiny t x y →
    Matched (wind G A N M c) w (e * P.H x * t) (u x) (u y)

/-- Ideal states `f` have a colored raw realization. Duration at
position x is `c * P.H x`; `w` is a weight budget and `e` an error scale. -/
def Dye (i : Ink P G) (c w e : ℝ) (f : P.X → State G M) :=
  ∃ (A N : Lab K), ∃ u, Dyed i c w e f (A := A) (N := N) u

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
