module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Strip
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Homogeneity of measurements on exact subwindows

Given records at all widths in (0, H], if any records at d and e
sit in a triangle for any record at d+e, a calm charge
is homogeneous on these records. Calmness alone rules out wild
additive behavior; no hypothesis of
the form “all records present well on one fixed grid” needed.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

variable {C : TriCat} {H : ℝ} (record : ℝ → C → Prop)

/-- A bound on complementary pairs. -/
@[expose] public def Calm (q : C → ℂ) : Prop :=
  ∀ A, ∃ c : ℝ, ∀ {X Y}, C.ext X A Y → C.ext Y A X → ‖q X‖ ≤ c

public theorem calm {q : C → ℂ} (P : Price C) {k : ℝ}
    (bound : ∀ X, ‖q X‖ ≤ k * P.mass X) : Calm q := by
  intro A
  obtain ⟨c, pc⟩ := complementary_bound P A
  exact ⟨|k| * c, fun {X} _ g g' =>
    (bound X).trans (mul_le_mul (le_abs_self _) (pc g g') (P.mass_nonneg X) (abs_nonneg _))⟩

public theorem slits
    (exists' : ∀ d ∈ Set.Ioc 0 H, ∃ X, record d X)
    (tri : ∀ {d e X Y Z}, 0 < d → 0 < e → d+e ≤ H →
      record d X → record e Y → record (d+e) Z → C.ext X Z Y)
    {q : C → ℂ} (hq : IsCharge q) (b : Calm q)
    {A} (full : record H A)
    {d X} (hd : 0 < d) (hd' : d < H) (h : record d X) :
    (H : ℂ) * q X = (d : ℂ) * q A := by
  have hH : 0 < H := hd.trans hd'
  let u (t : ℝ) (Y) := (H : ℂ) * q Y - (t : ℂ) * q A
  have uH : u H A = 0 := sub_self _

  have add {t s Y Z B} (ht : 0 < t) (hs : 0 < s) (hts : t+s ≤ H)
      (y : record t Y) (z : record s Z) (b : record (t+s) B) :
      u (t+s) B = u t Y + u s Z := by
    unfold u
    rw [hq (tri ht hs hts y z b), Complex.ofReal_add]
    ring
  have compl' {t Y} (ht : 0 < t) (lt : t < H) (y : record t Y) :
      ∃ Z, record (H-t) Z ∧ C.ext Y A Z ∧ C.ext Z A Y ∧ ‖u (H-t) Z‖ = ‖u t Y‖ := by
    have h' := sub_pos.mpr lt
    obtain ⟨Z, z⟩ := exists' _ ⟨h', sub_le_self _ ht.le⟩
    have e : t+(H-t) = H := add_sub_cancel ..
    have f : H-t+t = H := sub_add_cancel _ _
    refine ⟨Z, z, tri ht h' e.le y z (e.symm ▸ full),
      tri h' ht f.le z y (f.symm ▸ full), ?_⟩
    have g := add h' ht f.le z y (f.symm ▸ full)
    rw [f, uH] at g
    rw [eq_neg_of_add_eq_zero_left g.symm, norm_neg]

  let s := {v | ∃ (t : ℝ) (Y : C), 0 < t ∧ t < H ∧ record t Y ∧ v = ‖u t Y‖}
  have mem : ‖u d X‖ ∈ s := ⟨d, X, hd, hd', h, rfl⟩

  have bdd : BddAbove s := by
    obtain ⟨c, pc⟩ := b A
    use H * c + H * ‖q A‖
    rintro _ ⟨t, Y, ht, lt, y, rfl⟩
    obtain ⟨Z, _, g, g', _⟩ := compl' ht lt y
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg hH.le]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pc g g') hH.le)
      (mul_le_mul_of_nonneg_right lt.le (norm_nonneg _))

  -- Twice a small record gives a record with twice the error;
  -- every record shares its error norm with a small record by complementation.
  have below := le_csSup bdd mem
  have nn : 0 ≤ sSup s := (norm_nonneg _).trans below
  have small {t Y} (ht : 0 < t) (lt : t+t ≤ H) (y : record t Y) :
      ‖u t Y‖ ≤ sSup s / 2 := by
    rw [le_div_iff₀' (by norm_num : (0:ℝ)<2)]
    have ht2 := add_pos ht ht
    obtain ⟨B, b, bs⟩ : ∃ B, record (t+t) B ∧ ‖u (t+t) B‖ ≤ sSup s := by
      obtain l|e := lt.lt_or_eq
      · obtain ⟨B, b⟩ := exists' _ ⟨ht2, lt⟩
        exact ⟨B, b, le_csSup bdd ⟨_, B, ht2, l, b, rfl⟩⟩
      · rw [e]
        exact ⟨A, full, by rwa [uH, norm_zero]⟩
    rwa [add ht ht lt y y b, ← two_mul, norm_mul, Complex.norm_ofNat] at bs
  have : sSup s ≤ sSup s / 2 := by
    apply csSup_le ⟨_, mem⟩
    rintro _ ⟨t, Y, ht, lt, y, rfl⟩
    obtain l|l := le_total (t+t) H
    · exact small ht l y
    · obtain ⟨Z, z, _, _, eq⟩ := compl' ht lt y
      rw [← eq]
      exact small (sub_pos.mpr lt) (by linarith only [l]) z
  exact sub_eq_zero.mp ((norm_le_zero_iff.mp (below.trans (by linarith only [this]))) : u d X = 0)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

