module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Detectors from Bézout

Alternative clock construction. Given two comaximal gates `a,b`, the
finite geometric series for an inverse of b modulo powers of a has
linear growth under the height rules (by the *recursive* formula for
the sum). It may be packed along exponentially decreasing shells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Detector
open Forms

variable {R : Type} [CommRing R]

/-- No phantom element living over thin events. -/
def Tight (m : Mask R) : Prop :=
  ∀ (s : ℕ → Event), Thin s → ∀ x, (∀ n, m (s n) * x = x) → x = 0

/-- Shells on decreasing events. -/
def shell (s : ℕ → Event) (j : ℕ) := s j ⊓ (s (j+1))ᶜ

lemma shell_disjoint {s} (h : Thin s) : Pairwise (fun i j => Disjoint (shell s i) (shell s j)) := by
  suffices ∀ i j, i < j → Disjoint (shell s i) (shell s j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  intro i j hij
  exact (disjoint_compl_left (a := s (i+1))).mono inf_le_right (inf_le_left.trans (h.1 hij))

lemma shell_mass {s} (h : Thin s) (j : ℕ) : mass (shell s j) ≤ (1/2:ℝ)^(j+1) :=
  le_trans (MeasureTheory.measureReal_mono (show shell s j ≤ s j from inf_le_left)) (h.2 j)

lemma shell_sum {s} (h : Thin s) : Summable (fun j => mass (shell s j) * (j+1 : ℝ)) := by
  have hg : Summable (fun j : ℕ => (1/2:ℝ)^(j+1) * (j+1 : ℝ)) := by
    have hh := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2:ℝ)) (by norm_num)
    simpa [mul_comm] using (summable_nat_add_iff 1).mpr hh
  exact hg.of_nonneg_of_le (fun j => mul_nonneg (mass_nonneg _) (by positivity))
    (fun j => mul_le_mul_of_nonneg_right (shell_mass h j) (by positivity))

variable {m : Mask R} {s : ℕ → Event}

lemma shell_ext (hm : Tight m) (hs : Thin s) (n : ℕ) {x y : R}
    (h : ∀ j, n ≤ j → m (shell s j) * x = m (shell s j) * y) :
    m (s n) * x = m (s n) * y := by
  let z := m (s n) * (x-y)
  have hz (j) (hj : j ≤ n) : m (s j) * z = z := by
    unfold z
    rw [← mul_assoc, ← m.inf, inf_eq_right.mpr (hs.1 hj)]
  have hz' (j) (hj : n ≤ j) : m (s j) * z = z := by
    induction j, hj using Nat.le_induction with
    | base => exact hz _ le_rfl
    | succ j hj ih =>
      have H : m (shell s j) * z = 0 := by
        rw [show z = m (s n) * (x-y) from rfl, mul_left_comm, mul_sub, h j hj, sub_self, mul_zero]
      rw [shell, m.inf, m.compl, mul_comm (m (s j)), mul_assoc, ih, sub_mul, one_mul] at H
      exact (sub_eq_zero.mp H).symm
  rw [← sub_eq_zero, ← mul_sub]
  exact hm s hs z (fun j => (le_total j n).elim (hz _) (hz' _))

/-- truncated geometric inverse -/
def geo (a u v : R) : ℕ → R
  | 0 => v
  | j+1 => v + (a * u) * geo a u v j

/-- certificate on the n-th event -/
def beam (a u : R) (n j : ℕ) := a ^ (j-n) * u ^ (j+1)

variable {a b u v : R}

lemma geo_eq (h : a*u+b*v=1) (j : ℕ) : 1 - b * geo a u v j = (a*u)^(j+1) := by
  have hab : 1 - b*v = a*u := by rw [← h]; ring
  induction j with
  | zero => rw [geo, hab]; simp
  | succ j ih =>
    rw [geo, mul_add, ← sub_sub, hab, pow_succ, ← ih]
    ring

lemma beam_eq (a u : R) {n j} (hj : n ≤ j) :
    a ^ (n+1) * beam a u n j = (a*u)^(j+1) := by
  rw [beam, ← mul_assoc, ← pow_add, show n+1+(j-n)=j+1 by omega, mul_pow]

def Mixes (m : Mask R) (s : ℕ → Event) (P : R → Prop) (x : ℕ → R) : Prop :=
  ∃ a, P a ∧ ∀ j, m (shell s j) * a = m (shell s j) * x j

theorem solve {P : R → Prop}
    (hm : Tight m) (hs : Thin s) (h : a*u+b*v=1)
    (hg : Mixes m s P (geo a u v))
    (hb : ∀ n, Mixes m s P (beam a u n)) :
    ∃ w, P w ∧ ∃ z, (∀ n, P (z n)) ∧ Detects m a b s w z := by
  choose z hz ez using hb
  obtain ⟨w,hw,ew⟩ := hg
  refine ⟨w, hw, z, hz, fun n => shell_ext hm hs n (fun j hj => ?_)⟩
  calc
    _ = m (shell s j) * (1 - b * geo a u v j) := by
      rw [mul_sub, mul_sub, mul_left_comm _ b, ew, mul_left_comm b]
    _ = m (shell s j) * (a ^ (n+1) * beam a u n j) := by rw [geo_eq h, beam_eq _ _ hj]
    _ = _ := by rw [mul_left_comm, ← ez, mul_left_comm]


/-- Height majorant for truncated terms, in any ring carrying a
subadditive height on an admissible subset P. -/
structure Height (P : R → Prop) (f : R → ℝ) : Prop where
  one : P 1
  mul {x y} : P x → P y → P (x*y)
  add {x y} : P x → P y → P (x+y)
  f_one : f 1 = 0
  f_nonneg {x} : P x → 0 ≤ f x
  f_mul {x y} : P x → P y → f (x*y) ≤ f x + f y
  f_add {x y} : P x → P y → f (x+y) ≤ f x + f y

namespace Height
variable {P : R → Prop} {f : R → ℝ} (h : Height P f)
include h

lemma pow {x} (hx : P x) (n : ℕ) : P (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ]; exact h.mul ih hx

lemma f_pow {x} (hx : P x) (n : ℕ) : f (x^n) ≤ n * f x := by
  induction n with
  | zero => simp [h.f_one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (h.f_mul (h.pow hx _) hx).trans (add_le_add ih le_rfl)

variable (ha : P a) (hu : P u) (hv : P v)
include ha hu hv

lemma geo_mem (j) : P (geo a u v j) := by
  induction j with
  | zero => exact hv
  | succ j ih => exact h.add hv (h.mul (h.mul ha hu) ih)

lemma f_geo (j) : f (geo a u v j) ≤ (j+1 : ℝ) * (f a + f u + f v) := by
  induction j with
  | zero => simp [geo]; exact add_nonneg (h.f_nonneg ha) (h.f_nonneg hu)
  | succ j ih =>
    have hm := h.geo_mem ha hu hv j
    rw [geo, Nat.cast_succ, add_mul, one_mul]
    linarith [h.f_add hv (h.mul (h.mul ha hu) hm), h.f_mul ha hu, h.f_mul (h.mul ha hu) hm]

omit hv
lemma beam_mem (n j) : P (beam a u n j) := h.mul (h.pow ha _) (h.pow hu _)

lemma f_beam (n j) : f (beam a u n j) ≤ (j+1 : ℝ) * (f a + f u) := by
  rw [beam, mul_add, ← Nat.cast_succ]
  refine (h.f_mul (h.pow ha _) (h.pow hu _)).trans (add_le_add ?_ (h.f_pow hu _))
  refine (h.f_pow ha _).trans (mul_le_mul_of_nonneg_right ?_ (h.f_nonneg ha))
  norm_cast; omega

end Height

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Detector
