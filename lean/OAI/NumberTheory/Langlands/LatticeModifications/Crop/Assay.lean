module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Assay: output of preparation

We record three metric measurements for the two ideal states and the
exact coupon beam.

* Squared norm: quadratic with a mild linear perturbation (the
  "moment"). This matters despite the huge time on the long end.
* Pairwise squared distance: quadratic *without* the perturbation.
* Squared distance on the long end to the true coupon beam: small.

All errors additive on squared distances in units of height squared,
to accommodate tensoring arbitrarily many rows. The moment is also
additive; it is supplied as a fixed baseline plus a correction depending
on position, with the latter Lipschitz and affine on certain movements.

We also require availability of the raw (dye) data for each end.

Voltage time corresponds to physical time by factor M².
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Lab

/-- Voltage time of long end. -/
def late (m : Micro) (h : ℝ) := m.M^48 * h

/-- Voltage time of short end. -/
def early (m : Micro) (h : ℝ) := m.M^(1/10:ℝ) * h / m.M^2

structure Chart {X : Type} [MetricSpace X] [Zero X]
    (l s V b d : ℝ) (z y n : X) : Prop where
  long : |dist y 0 ^ 2 - (l^2 * V + 2*l*b)| ≤ d
  short : |dist n 0 ^ 2 - (s^2 * V + 2*s*b)| ≤ d
  pair : |dist y n ^ 2 - (l-s)^2 * V| ≤ d
  close : dist y z ^ 2 ≤ d

def Linear (f : ℝ → ℝ) : Prop :=
  ∃ a b, ∀ s ∈ span, f s = a*s + b

variable {K : LabelKit} {G : Geo K} {P : Pool}

def tolerance (m : Micro) := (m.M^300)⁻¹

structure Assay (m : Micro) (i : Ink P G)
    {A : Lab K} (r : P.Token → RayBeam (State G A))
    (f : P.X → ℝ) : Prop where
  linear {x} : P.path x → Linear (f ∘ x)
  tiny {t x y} : P.tiny t x y → |f x - f y| ≤ tolerance m * P.H x * t
  variance {x k} : P.admits x k → (r k).variance = m.peak^2
  pair : ∃ (b : ℝ) (y n : P.X → State G A),
    (∃ c, Dye i c 1 (tolerance m) y) ∧
    (∃ c, Dye i c 1 (tolerance m) n) ∧
    ∀ x k, P.admits x k →
      |b + f x| ≤ m.M ^ (0.01:ℝ) * P.H x ∧
      Chart (late m (P.H x)) (early m (P.H x)) (m.peak^2) (b + f x)
        (m.M ^ (-1.9:ℝ) * P.H x ^ 2)
        ((r k).point (late m (P.H x))) (y x) (n x)

namespace Chart

variable {X : Type} [MetricSpace X] [Zero X] {z y n : X} {l s V b d : ℝ}

lemma mono (h : Chart l s V b d z y n) {d'} (hd : d ≤ d') :
    Chart l s V b d' z y n :=
  ⟨h.long.trans hd,h.short.trans hd,h.pair.trans hd,h.close.trans hd⟩

lemma scale (k : ℝ) (h : Chart (k*l) (k*s) V b d z y n) :
    Chart l s (k^2*V) (k*b) d z y n :=
  ⟨by convert h.long using 3; ring,
    by convert h.short using 3; ring,
    by convert h.pair using 3; ring, h.close⟩

lemma expand (h : Chart l s V b d z y n)
    {Y : Type} [MetricSpace Y] [Zero Y]
    (F : ℝ → X → Y) (g : F 0 0 = 0) (W : ℝ)
    (hl : 0 ≤ l) (hs : 0 ≤ s)
    (f : ∀ t u, 0 ≤ t → 0 ≤ u → ∀ a c,
      dist (F t a) (F u c) ^ 2 = dist a c ^ 2 + (t-u)^2*W) :
    Chart l s (V+W) b d (F l z) (F l y) (F s n) where
  long := by rw [← g,f l 0 hl le_rfl]; convert h.long using 2; ring
  short := by rw [← g,f s 0 hs le_rfl]; convert h.short using 2; ring
  pair := by rw [f _ _ hl hs]; convert h.pair using 2; ring
  close := by rw [f _ _ hl hl]; convert h.close using 1; ring

lemma pi {ι : Type} [Fintype ι] {A : Lab K} {a : ι → Lab K}
    (p : Parts A a) (V b d : ι → ℝ) (z y n : ∀ j, State G (a j))
    (h : ∀ j, Chart l s (V j) (b j) (d j) (z j) (y j) (n j)) :
    Chart l s (∑ j, V j) (∑ j, b j) (∑ j, d j) (tensPi p z) (tensPi p y) (tensPi p n) where
  close := by rw [dist_tensPi]; exact Finset.sum_le_sum fun j _ => (h j).close
  long := by
    rw [← tensPi_zero p, dist_tensPi, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => (h j).long)
  short := by
    rw [← tensPi_zero p, dist_tensPi, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => (h j).short)
  pair := by
    rw [dist_tensPi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => (h j).pair)

end Chart

abbrev Massive (m : Micro) : Prop :=
  1 < m.M ∧ 1000000000000 ≤ m.lg ∧ Real.log m.M = m.lg ∧
  m.lg ≤ m.M ^ (0.000001:ℝ)

/-- Reserve probability price: pole accuracy will beat this. -/
def reserve (m : Micro) := Real.exp (-(m.M^4))

lemma reserve_pos (m : Micro) : 0 < reserve m := Real.exp_pos _

positivity_by Crop.reserve _ using reserve_pos

/-- Reserve shift per height for one pole move. -/
def microstep (m : Micro) := (m.M^120)⁻¹

lemma microstep_pos (m : Micro) : 0 < microstep m := by unfold microstep; positivity

positivity_by Crop.microstep _ using microstep_pos

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
