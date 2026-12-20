module

public import OAI.NumberTheory.ShaFiniteness.Ops.Space

/-!
# Equality forcing for one test under a comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ops.Comparison
open OAI.NumberTheory.HeckeWeil.AR

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H)

lemma avg_const (c : ℝ) : ∑ i, f.wt i * c = c := by
  rw [← Finset.sum_mul, f.sum_one, one_mul]

lemma avg_mono {a b : Bool → ℝ} (h : ∀ i, a i ≤ b i) :
    ∑ i, f.wt i * a i ≤ ∑ i, f.wt i * b i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (f.pos i).le

lemma eq_of_avg {a b : Bool → ℝ} (h : ∀ i, a i ≤ b i)
    (he : ∑ i, f.wt i * a i = ∑ i, f.wt i * b i) (i) : a i = b i :=
  mul_left_cancel₀ (f.pos i).ne' ((Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (f.pos i).le)).mp he i (Finset.mem_univ _))

lemma match_len {x : s.X} {y : ∀ i, (t i).X}
    (le : ∀ i, f.g i x ≤ y i) (max : ∀ i, len (y i) ≤ len x) (i) :
    len (y i) = len x ∧ f.g i x = y i := by
  have eq := f.eq_of_avg (fun j => (len_mono (le j)).trans (max j))
    ((f.g_len x).trans (f.avg_const _).symm) i
  exact ⟨(max i).antisymm (eq.ge.trans (len_mono (le i))),
    eq_of_len_eq (le i) ((len_mono (le i)).antisymm ((max i).trans eq.ge))⟩

lemma match_neg {x : s.X} {y : ∀ i, (t i).X}
    (le : ∀ i, y i ≤ f.g i x) (max : ∀ i, len x ≤ len (y i)) (i) :
    len (y i) = len x ∧ f.g i x = y i := by
  have eq := f.eq_of_avg (fun j => (max j).trans (len_mono (le j)))
    ((f.avg_const _).trans (f.g_len x).symm) i
  exact ⟨((len_mono (le i)).trans eq.ge).antisymm (max i),
    (eq_of_len_eq (le i) ((len_mono (le i)).antisymm (eq.ge.trans (max i)))).symm⟩

variable (e : ℕ ↪ ℕ) (c : V → Chamber)

/-- Average energy in the comparison outputs. -/
def avgEnergy (c : V → Chamber) : ℝ :=
  ∑ i, f.wt i * size ((t i).atom c) ^ 2

/-- RMS error in intertwining an atom. -/
def rms : ℝ :=
  √(∑ i, f.wt i * dist (f.g i (s.atom (readdr e c))) ((t i).atom c) ^ 2)

lemma rms_sq : f.rms e c ^ 2 =
    ∑ i, f.wt i * dist (f.g i (s.atom (readdr e c))) ((t i).atom c) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (f.pos i).le (sq_nonneg _))

lemma polarization :
    f.rms e c ^ 2 + 2 * f.surplus e c =
      f.avgEnergy c - size (s.atom (readdr e c)) ^ 2 := by
  let x := s.atom (readdr e c)
  have pol (i) :
      f.wt i * dist (f.g i x) ((t i).atom c) ^ 2 =
        f.wt i * size (f.g i x) ^ 2 + f.wt i * size ((t i).atom c) ^ 2 -
          2 * (f.wt i * pair ((t i).atom c) (f.g i x)) := by
    rw [dist_comm, dist_sq_eq]; ring
  simp only [rms_sq, surplus, avgEnergy, ← show x = s.atom (readdr e c) from rfl, pol,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, f.g_size, ← Finset.mul_sum]
  ring

variable {e c}

lemma avgEnergy_le
    (max : ∀ i, size ((t i).atom c) ^ 2 ≤ size (s.atom (readdr e c)) ^ 2) :
    f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2 :=
  (f.avg_mono max).trans (f.avg_const _).le

lemma match_atom
    (max : ∀ i, size ((t i).atom c) ^ 2 ≤ size (s.atom (readdr e c)) ^ 2)
    (nn : 0 ≤ f.surplus e c) (i) :
    size ((t i).atom c) ^ 2 = size (s.atom (readdr e c)) ^ 2 ∧
      f.g i (s.atom (readdr e c)) = (t i).atom c := by
  have p := f.polarization e c
  have b := f.avgEnergy_le max
  have n := sq_nonneg (f.rms e c)
  constructor
  · refine f.eq_of_avg max ?_ i
    rw [f.avg_const, ← avgEnergy]
    linarith
  · apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine (f.eq_of_avg (fun j => sq_nonneg (dist (f.g j (s.atom (readdr e c))) ((t j).atom c))) ?_ i).symm
    rw [f.avg_const, ← f.rms_sq]
    linarith

lemma surplus_nonpos (h : f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2) :
    f.surplus e c ≤ 0 := by linarith [f.polarization e c, sq_nonneg (f.rms e c)]

lemma auxiliary_estimate {x : s.X} (ha : f.Auxiliary e x)
    (h : f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2) :
    pair x (s.atom (readdr e c)) ≤ size l ^ 2 / 2 := by
  have up : pair l (s.atom (readdr e c)) ≤ size l * f.rms e c := f.upper _ c
  linarith [ha.lower c, f.polarization e c, sq_nonneg (size l - f.rms e c)]

end OAI.NumberTheory.ShaFiniteness.Ops.Comparison
