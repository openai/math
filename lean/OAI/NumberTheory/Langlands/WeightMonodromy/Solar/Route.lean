module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Harvest
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Homogeneity

/-!
# From harvests to optics

A trajectory (`Route`) satisfying geometric conditions and the
harvest criterion becomes an optical signal of the stated fee.
This will handle polygons and certified blades.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter LMS

variable {R V : Type} [CommRing R] {O : Office R V} {A B : Row Wires}

structure Route (O : Office R V) (y : ℝ → Ticket R A) (v : ℝ) : Prop where
  sound {t : ℝ} (ht : 0 ≤ t) : Sound O (y t)
  anchored {t : ℝ} (ht : 0 ≤ t) : ((y t).play O.star).Anchored
  centered (j) {t : ℝ} (ht : 0 ≤ t) : (O j).M.sys.Centered ((y t).pt (O j))
  start (j) : (y 0).pt (O j) = 0
  scale (j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist ((y s).pt (O j)) ((y t).pt (O j)) ^ 2 = (s-t)^2 * v

abbrev Office.sys (O : Office R V) (j) := (O j).M.sys

/-- Optical signals for the collection of thermal ports, admitting
all routes with harvest. -/
structure Optics (O : Office R V) where
  q : LMS.Signals O.wt O.sys O.base
  admitted {A : Row Wires} {x : Trace O.sys A} {y : ℝ → Ticket R A} {v c : ℝ}
      (hy : Route O y v) (h : Harvest O y v c)
      (eq : ∀ j t, 0 ≤ t → (y t).pt (O j) = x j t) :
    q.cap x c

class OpticsAPI : Prop where
  optics {R V : Type} [CommRing R] (O : Office R V) : Nonempty (Optics O)

structure Emits (x : Trace O.sys A) (y : ℝ → Ticket R A) (v rank : ℝ) : Prop where
  route : Route O y v
  eq (j) (t : ℝ) (ht : 0 ≤ t) : x j t = shift ((y t).pt (O j)) (t * rank)

-- Sub-APIs.
class TestRouteAPI : Prop where
  test {R V : Type} [CommRing R] (O : Office R V) {A : Row Wires} (m : Test A) :
    ∃ y v rank, Emits (m.trace O.sys) y v rank ∧ Harvest O y v 0 ∧ Pass O (y 1).dn

class MundaneAPI : Prop where
  harvest {R V : Type} [CommRing R] {O : Office R V} {A : Row Wires}
    {y : ℝ → Ticket R A} {v : ℝ}
    (hy : Route O y v) (p : ∀ t : ℝ, 0 < t → Pass O (y t).up) :
    Harvest O y v 0

def cross {I J : Type} (x : Sheet Space (I → R)) (y : Sheet Space (J → R)) :
    Sheet Space (I × J → R) :=
  x.zipWith y (fun v w ij => v ij.1 * w ij.2)

def Ticket.mul (x : Ticket R A) (y : Ticket R B) : Ticket R (A * B) where
  dn i := cross (x.dn i) (y.dn i)
  up i := cross (x.up i) (y.up i)

class JointAPI : Prop where
  mul {R V : Type} [CommRing R] {O : Office R V} {A B : Row Wires}
    {x : ℝ → Ticket R A} {y : ℝ → Ticket R B} {v v' c d : ℝ}
    (hx : Harvest O x v c) (hy : Harvest O y v' d) :
    Harvest O (fun t => (x t).mul (y t)) (v + v') (c+d)

section
variable {y : ℝ → Ticket R A} {v : ℝ}

lemma Route.nonneg (h : Route O y v) : 0 ≤ v := by
  have := h.scale O.base zero_le_one le_rfl
  rw [sub_zero, one_pow, one_mul] at this
  exact this ▸ sq_nonneg _

end

lemma burn_cross {I J : Type} (P : Port R) (t : P.T.Tag)
    (x : Sheet Space (I → R)) (y : Sheet Space (J → R)) :
    P.burn t (cross x y) = cross (P.burn t x) (P.burn t y) := by
  simp only [cross, Port.burn, Sheet.map_zipWith, Sheet.zipWith_map_left, Sheet.zipWith_map_right]
  apply Sheet.zipWith_congr
  intro x _ y _
  ext
  exact map_mul ..

lemma Ticket.play_mul (x : Ticket R A) (y : Ticket R B) (P : Port R) :
    (x.mul y).play P = (x.play P).mul (y.play P) := by
  apply Thermal.Raw.ext
  · funext _ _
    exact burn_cross ..
  · funext _ _
    exact burn_cross ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
