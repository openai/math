module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Rank

/-!
# Hitting a degree

Some calculations at the mid-floor extracting degree k for integral
coefficients.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

/-- The measuring floor for degree k. -/
@[expose] def mid (k : ℤ) : ℝ := -(k : ℝ) - 1 / 2

lemma mid_lt (k : ℤ) : mid k < -k := by unfold mid; linarith

variable {C E : TriCat.{0}} {P : Price C} {k : ℤ} {X Y Z : C} {Q : Price E}

lemma miss_eq {p : ℝ} {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g)
    (h : P.High p X) : miss P p f = P.r p Z := by
  rw [miss, ← P.rk_add p t, P.rk_epi_of_high t h]
  exact add_sub_cancel_left _ _

lemma pure_mid (h : P.IsIntegral) (k : ℤ) (X : C) :
    P.Icc (-k) (-k) (P.piece (mid k) (mid k + 1) X) := by
  obtain ⟨l, u⟩ := P.piece_ioc (mid k) (mid k + 1) X
  constructor
  · have a : ((-k-1 : ℤ) : ℝ) ≤ mid k := by unfold mid; push_cast; linarith
    simpa using h.high_iff_ge.mp (P.high_mono l a)
  · rw [← Int.cast_neg]
    exact (h.low_iff (by push_cast; unfold mid; linarith)
      (by push_cast; unfold mid; linarith)).mp u

lemma r_mid (h : P.IsIntegral) (k : ℤ) (X : C) :
    P.r (mid k) X = P.mass (P.piece (mid k) (mid k + 1) X) := by
  rw [Price.r, P.Z_pure (pure_mid h k X), turnIm_smul, turnIm_ray,
    show Real.pi * (-k - mid k) = Real.pi / 2 by unfold mid; ring,
    Real.sin_pi_div_two, mul_one]

lemma tail_mid (h : P.IsIntegral) {p : ℝ} (hp : p < -k + 1) (X : C) :
    P.mass (P.lower p X) ≤ P.mass (P.lower (mid k) X) + P.r (mid k) X := by
  rw [r_mid h, P.mass_piece (by linarith), add_sub_cancel]
  by_cases a : p ≤ mid k + 1
  · exact P.monotone_mass_lower X a
  · have lo : ((-k : ℤ) : ℝ) ≤ mid k + 1 := by push_cast; unfold mid; linarith
    rw [← Int.cast_neg] at hp
    rw [h.mass_lower_eq (lo.trans (not_le.mp a).le) hp,
        h.mass_lower_eq lo ((not_le.mp a).trans hp)]

variable {F : C ⥤ E}

/-- Vanishing of the measured degree survives exact zero-loss functors. -/
lemma r_mid_zero (h : P.IsIntegral) (ex : TriCat.Exact F) (s : P.Sends Q F 0)
    (hx : P.r (mid k) X = 0) : Q.r (mid k) (F.obj X) = 0 := by
  rw [r_mid h, P.mass_eq_zero_iff] at hx
  have c := P.cut_upper (show mid k ≤ mid k + 1 by linarith) X
  have gx := s.ge (P.high_ge (c.high_iff.mpr hx))
  rw [sub_zero] at gx
  have lx := s.low (P.lower_low (mid k) X)
  rw [add_zero] at lx
  refine le_antisymm ?_ (Q.r_nonneg _ _)
  calc
    _ ≤ _ := Q.r_triangle _ ((P.cut _ X).ext.map ex)
    _ = 0 := by rw [Q.r_ge gx, Q.r_low lx, add_zero]

lemma hits_iff {q : X ⟶ Y} {g : Y ⟶ Z} (h : P.Icc (-k) (-k) X) (t : C.tri q g) :
    Hits P k q ↔ P.r (mid k) Z = 0 := by
  rw [← miss_eq t (h.1 (mid_lt k)), miss, sub_eq_zero]
  exact ⟨fun s => s.epi.symm, fun s => ⟨h, s.symm⟩⟩

lemma Hits.map {q : X ⟶ Y} (a : Hits P k q) (h : P.IsIntegral)
    (ex : TriCat.Exact F) (s : P.Sends Q F 0) : Hits Q k (F.map q) := by
  have hx : Q.Icc (-k) (-k) (F.obj X) :=
    ⟨by simpa using s.ge a.pure.1, by simpa using s.low a.pure.2⟩
  obtain ⟨_, _, t⟩ := C.cone q
  exact (hits_iff hx (ex t)).mpr (r_mid_zero h ex s ((hits_iff a.pure t).mp a))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
