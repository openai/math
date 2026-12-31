module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Code.Cipher
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Play
import OAI.NumberTheory.Langlands.Traffic
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Book.Book

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Combinatorics.Langlands

/-! # Decoding bounds in a sparse book -/

section
open Real

namespace Code
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {D : ℝ} {s t : Reading Ω}

def loss (D : ℝ) := 200 * (1 + 2 * log (Nat.card (Ticket D)))

private theorem traffic (h : Reversible D s t) : s.traffic t ≤ log (Nat.card (Ticket D)) := by
  obtain ⟨f, hf⟩ := h
  rw [Reading.traffic_le_iff]
  intro x
  have pick (a : Ticket D) : ∃ z ∈ s.part.cell x, ∀ y ∈ s.part.cell x, f y = a → f z = a := by
    by_cases h : ∃ z ∈ s.part.cell x, f z = a
    · exact h.imp fun _ hz => ⟨hz.1, fun _ _ _ => hz.2⟩
    · exact ⟨x, by simp, fun y hy ha => (h ⟨y, hy, ha⟩).elim⟩
  choose z hz hz' using pick
  have subset : s.meets t x ⊆ Set.range (t.part.label ∘ z) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨f y, Partn.label_eq.mpr ?_⟩
    refine (hf _ _ (hz' (f y) y hy rfl)).mp (Partn.label_eq.mp ?_)
    exact (Partn.label_eq.mpr (hz _)).symm.trans (Partn.label_eq.mpr hy)
  exact (logSize_mono subset).trans (logSize_range_le _)

theorem Reversible.dist_sq (h : Reversible D s t)
    {X : Type*} [MetricSpace X] [Zero X] {B : Book Ω X} (hB : B.Sparse) :
    dist (B s.point) (B t.point)^2 ≤ loss D * B.rate := by
  have h' : Reversible D t s := h.imp fun _ hf x y a => (hf x y a).symm
  refine (hB s t).trans ?_
  rw [loss, mul_right_comm 200 _ B.rate, two_mul, Reading.toll]
  have := B.rate_nonneg
  gcongr
  · exact traffic h
  · exact traffic h'

end Code
end

/-! # Digit size and phase tests -/

section
open Real

def k (m : ℝ) : ℕ := ⌈exp m⌉₊

instance (m) : NeZero (k m) := ⟨by unfold k; positivity⟩

theorem log_k (m) : m ≤ log (k m) := by
  rw [← exp_le_exp, exp_log (by exact_mod_cast NeZero.pos (k m) : (0:ℝ) < k m)]
  exact Nat.le_ceil _

namespace Code
variable {Y : Type} [AddCommGroup Y] {b : Y} {χ : Y →+ UnitAddCircle}
  {m C : ℝ}

private theorem bounds (hm : 0 ≤ m) :
    exp m ≤ k m ∧ (k m:ℝ) ≤ 2 * exp m := by
  refine ⟨Nat.le_ceil _, ?_⟩
  unfold k
  linarith [Nat.ceil_lt_add_one (exp_pos m).le, one_le_exp hm]

theorem rev_small (hm : 0 ≤ m) (hC : 1 ≤ C) (h : ‖χ b‖ ≤ exp (-2*m)) :
    Reversible (4*C) (low (k m) b) ((low (k m) b).comap (flip (k m) χ)) := by
  apply reversible_small _ _ (by linarith)
  rw [abs_slope]
  calc
    _ ≤ 2 * exp m * exp (-2*m) * (2 * exp m) := by
      gcongr <;> exact (bounds hm).2
    _ = 4 := by
      rw [neg_mul, exp_neg, two_mul m, exp_add]
      field_simp
      ring
    _ ≤ _ := by linarith

theorem rev_spike (hm : 0 ≤ m) (hC : 1 ≤ C)
    (h : ‖χ b‖ ∈ Set.Icc (C⁻¹ * exp (-m)) (C * exp (-m))) :
    Reversible (4*C) (aux Y (k m)) (new (k m) b χ (slope (k m) b χ)) := by
  apply reversible_spike _ _ (by linarith) <;> rw [abs_slope]
  · calc
      _ ≤ 2 * exp m * (C * exp (-m)) := by
        gcongr
        · exact (bounds hm).2
        · exact h.2
      _ = 2 * C := by rw [exp_neg]; field_simp
      _ ≤ _ := by linarith
  · calc
      _ ≤ C⁻¹ := by gcongr; linarith
      _ = exp m * (C⁻¹ * exp (-m)) := by rw [exp_neg]; field_simp
      _ ≤ _ := by
        gcongr
        · exact (bounds hm).1
        · exact h.1

end Code
end

/-! # Play by word permutation -/

section
open Real

namespace Code

abbrev Ω (Y : Type) (m : ℝ) := Word Y (k m)

def rate (m : ℝ) := (log (k m))⁻¹

def gain (Y : Type) (m : ℝ) := log (k m) / log (Nat.card (Ω Y m))

variable {Λ Y : Type} [AddCommGroup Y] [Finite Y]

def marks (b : Λ → Y) (χ : Λ → Y →+ UnitAddCircle) (m C : ℝ) : Marks Λ where
  quiet l h := ‖χ h (b l)‖ ≤ exp (-2*m)
  flash l h := ‖χ h (b l)‖ ∈ Set.Icc (C⁻¹ * exp (-m)) (C * exp (-m))

def play (b : Λ → Y) (χ : Λ → Y →+ UnitAddCircle) (m : ℝ) : Play (Ω Y m) Λ where
  x l := (low (k m) (b l)).negPoint
  u := (aux Y (k m)).point
  v := BookPoint.const (-gain Y m)
  star h := flip (k m) (χ h)

theorem log_size (Y : Type) [AddCommGroup Y] [Finite Y] (m) :
    log (Nat.card (Ω Y m)) = log (Nat.card Y) + 2 * log (k m) := by
  unfold Ω Word
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.cast_mul, Nat.cast_mul]
  have hy : (Nat.card Y:ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hk : (k m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (k m)
  rw [log_mul hy (mul_ne_zero hk hk), log_mul hk hk, two_mul]

private def hot (i : Digit) : Digit → ℝ := Set.indicator {i} 1

private theorem omission {A : Type} [Finite A] (p : Page A Digit) (i : Digit) :
    (p.read ({i}ᶜ)).negPoint = p.point (-hot i) := by
  rw [← p.point_indicator_sub_one]
  congr 1
  ext j
  by_cases h : j = i <;> simp [hot, h]

private theorem dot {A : Type} (p : Page A Digit) (i : Digit) (z) :
    p.dot (hot i) z = p.weight i * z i := by
  rw [Page.dot, Finset.sum_eq_single i]
  · simp [hot]
  · intro j _ h; simp [hot, h]
  · simp

private theorem angle {X : Type} [MetricSpace X] [Zero X] {m} (b : Y) (B : Book (Ω Y m) X) :
    pairing (B (low (k m) b).negPoint) (B (aux Y (k m)).point) = 0 := by
  rw [low, omission, ← lowPage_aux b, ← Page.point_indicator, B.pairing_point,
    Page.dot_neg_left, dot]
  simp [dz, du]

private theorem gain_dot {X : Type} [MetricSpace X] [Zero X] {m} (b : Y)
    (B : Book (Ω Y m) X) (g : ℝ) :
    pairing (B (low (k m) b).negPoint) (B (BookPoint.const (-g))) =
      B.rate * (log (k m) * g) := by
  rw [low, omission, ← (lowPage _ b).point_const, B.pairing_point, Page.dot_neg_left, dot]
  change _ * - (log (Nat.card (ZMod (k m))) * -g) = _
  rw [Nat.card_zmod, mul_neg _ g, neg_neg]

private theorem ex (m) (b : Y) : (low (k m) b).negPoint.energy = log (k m) := by
  rw [low, omission, Page.energy_point, Page.dot_neg_left, Page.dot_neg_right, dot, neg_neg]
  change log (Nat.card (ZMod (k m))) * hot dz dz = _
  simp [hot]

private theorem eu (m) : (aux Y (k m)).point.energy = log (k m) := by
  rw [aux, ← Page.point_indicator, Page.energy_point]
  change Page.dot raw (hot du) (hot du) = _
  rw [dot]
  change log (Nat.card (ZMod (k m))) * hot du du = _
  simp [hot]

private theorem ev (m) (g : ℝ) :
    (BookPoint.const (-g) : BookPoint (Ω Y m)).energy =
      g ^ 2 * log (Nat.card (Ω Y m)) := by
  rw [← raw.point_const, Page.energy_point,
    show (fun _ : Digit => -g) = -g • (1 : Digit → ℝ) from by ext; simp,
    Page.dot_smul_left, Page.dot_smul_right, Page.dot_one_one]
  ring

private theorem cancel {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] {m}
    (b : Y) (χ : Y →+ UnitAddCircle) (B : Book (Ω Y m) X) (c : ℝ) :
    coneAdd (B ((low (k m) b).comap (flip (k m) χ)).negPoint)
      (B (new (k m) b χ c).point) = 0 := by
  rw [← spike_outer _ _ c, omission, new, ← Page.point_indicator, ← B.map_point_add]
  rw [hot, neg_add_cancel, Page.point_zero, B.map_zero]

theorem ready (b : Λ → Y) (χ : Λ → Y →+ UnitAddCircle)
    {m C ε : ℝ} (hm : 0 < m) (hC : 1 ≤ C)
    (he : loss (4*C) * rate m ≤ ε^2) :
    (play b χ m).Ready (marks b χ m C) ε (gain Y m) (rate m) := by
  have hk : 0 < log (k m) := hm.trans_le (log_k m)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact Equiv.ext (flip_flip (k m) (χ h))
  · intro l
    simp only [play, ex, rate, inv_mul_cancel₀ hk.ne']
  · simp only [play, eu, rate, inv_mul_cancel₀ hk.ne']
  · have hy : 0 < log (Nat.card (Ω Y m)) := by
      rw [log_size]
      linarith [log_nat_nonneg (Nat.card Y)]
    simp only [play, ev, rate, gain]
    field_simp
  intro X _ _ _ a ha B r s
  have bound : loss (4*C) * B.rate ≤ ε^2 * a := by
    rw [r, mul_comm a, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he ha
  refine ⟨fun l => angle _ _, ?_, ?_, ?_⟩
  · intro l
    simp only [play, gain_dot, r, rate]
    field_simp
  · intro l h ok
    simp only [Play.y, play, ← Reading.negPoint_comap, B.dist_negPoint]
    exact ((rev_small hm.le hC ok).dist_sq s).trans bound
  · intro l h ok
    simp only [Play.y, play, ← Reading.negPoint_comap]
    apply le_trans _ (((rev_spike hm.le hC ok).dist_sq s).trans bound)
    gcongr
    rw [← cancel (b l) (χ h) B (slope (k m) (b l) (χ h))]
    exact (dist_coneAdd_le ..).trans (by simp)

end Code
end
