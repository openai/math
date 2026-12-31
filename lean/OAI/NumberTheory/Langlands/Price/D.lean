module

public import OAI.NumberTheory.Langlands.PriceSector

/-!
# High-cut test and mass window

In particular, an alternative triangle-inequality proof for the tests
`r` of P4 vertices:mass. No long-exact sequences needed. Use the imaginary
charge `D` on upper truncations; besides implying the inequality for `r`,
its triangle inequality streamlines extremal comparisons when moving
prices.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Price C)
  {A X B Y : C} {p q : ℝ}

lemma D_eq (t : P.IsCut p A X B) : P.D p X = turnIm p (P.Z A) :=
  congrArg (turnIm p) (P.Z_iso t.upper.some)

lemma D_high (h : P.High p X) : P.D p X = turnIm p (P.Z X) :=
  P.D_eq (P.cut_high h)

lemma D_low (l : P.Low p X) : P.D p X = 0 := by
  rw [P.D_eq (P.cut_low l), P.Z_zero (isZero_zero _), turnIm_zero]

lemma D_split (p : ℝ) (t : P.IsCut q A X B) : P.D p X = P.D p A + P.D p B := by
  unfold D
  rw [P.add (t.map_upper p).ext, turnIm_add]

lemma D_iso (p : ℝ) (e : X ≅ Y) : P.D p X = P.D p Y :=
  congrArg (turnIm p) (P.Z_iso (P.upper_iso p e).some)

lemma D_susp (s : C.susp X Y) (p : ℝ) : P.D (p+1) Y = P.D p X := by
  unfold D
  rw [P.Z_susp (P.upper_susp s p), turnIm_neg, turnIm_add_one, neg_neg]

lemma D_nonneg (l : P.Low (p+1) X) : 0 ≤ P.D p X :=
  P.turnIm_nonneg ⟨P.upper_high _ _, (P.cut p X).low_A l⟩

lemma turnIm_le_D (h : P.Ge (p-1) X) : turnIm p (P.Z X) ≤ P.D p X := by
  have t := P.cut p X
  rw [P.add t.ext, turnIm_add, P.D_eq t]
  exact add_le_of_nonpos_right (P.turnIm_nonpos_closed ⟨(t.ge_of_ge h).2, t.low⟩)

lemma D_ge (h : P.Ge p X) : P.D p X = turnIm p (P.Z X) := by
  have t := P.cut p X
  rw [P.add t.ext, turnIm_add, P.D_eq t,
    (P.pure_onRay ⟨(t.ge_of_ge h).2, t.low⟩).turnIm_self, add_zero]

lemma D_add_high (t : C.ext A X B) (h : P.High p A) :
    P.D p X = turnIm p (P.Z A) + P.D p B := by
  have k := P.cut p B
  obtain ⟨_, t, e⟩ := t.assoc' k.ext
  rw [P.D_eq ⟨P.high_ext e h k.high, k.low, t⟩, P.add e, turnIm_add, P.D_eq k]

lemma D_add_low (t : C.ext A X B) (l : P.Low p B) : P.D p X = P.D p A := by
  have k := P.cut p A
  obtain ⟨_, t, e⟩ := k.ext.assoc t
  rw [P.D_eq ⟨k.high, P.low_ext e k.low l, t⟩, P.D_eq k]

lemma D_le (t : C.ext A X B) (l : P.Low p A) : P.D p X ≤ P.D p B := by
  -- Compose upper X → X → B. The cone J has phase ≤ p+1.
  have k := P.cut p X
  obtain ⟨_, s⟩ := C.exists_susp A
  obtain ⟨J, e, d⟩ := k.ext.assoc (t.rot s)
  have h : P.Low (p+1) J :=
    P.low_ext d (P.low_mono k.low (by linarith)) ((P.low_susp s).mpr l)
  rw [P.D_add_high e k.high, P.D_eq k]
  exact le_add_of_nonneg_right (P.D_nonneg h)

lemma D_triangle (p : ℝ) (t : C.ext A X B) : P.D p X ≤ P.D p A + P.D p B := by
  -- Remove upper A and apply D_le.
  have k := P.cut p A
  obtain ⟨_, e, d⟩ := k.ext.assoc t
  rw [P.D_add_high e k.high, P.D_eq k]
  exact add_le_add le_rfl (P.D_le d k.low)

/-- Extremal comparison across a triangle in a one-turn overlap. -/
lemma turnIm_le_D_of_ext (t : C.ext A X B) (h : P.Ge (p-1) A) (l : P.Low (p+1) B) :
    turnIm p (P.Z A) ≤ P.D p X := by
  obtain ⟨_, s⟩ := C.exists_loop B
  exact (P.turnIm_le_D h).trans (P.D_le (t.rot' s) ((P.low_susp s).mp l))

lemma r_eq (p : ℝ) (X : C) : P.r p X = P.D p X + P.D (p+1) X := by
  unfold D r
  rw [P.add (P.cut_upper (a := p) (b := p+1) (by linarith) X).ext,
    turnIm_add, turnIm_add_one]
  ring

lemma r_nonneg (p : ℝ) (X : C) : 0 ≤ P.r p X :=
  P.turnIm_nonneg (P.piece_ioc _ _ _)

lemma r_triangle (p : ℝ) (t : C.ext A X B) : P.r p X ≤ P.r p A + P.r p B := by
  simp only [r_eq]
  rw [add_add_add_comm (P.D p A)]
  exact add_le_add (P.D_triangle _ t) (P.D_triangle _ t)

lemma r_split (p : ℝ) (t : P.IsCut q A X B) : P.r p X = P.r p A + P.r p B := by
  unfold r
  rw [P.add (t.map_piece p (p+1)).ext, turnIm_add]

lemma r_iso (p : ℝ) (e : X ≅ Y) : P.r p X = P.r p Y := by
  rw [r_eq, r_eq, P.D_iso _ e, P.D_iso _ e]

lemma r_susp (s : C.susp X Y) (p : ℝ) : P.r (p+1) Y = P.r p X := by
  rw [r_eq, r_eq, P.D_susp s, P.D_susp s]

lemma r_low (l : P.Low p X) : P.r p X = 0 := by
  rw [r_eq, P.D_low l, P.D_low (P.low_mono l (by linarith)), add_zero]

lemma r_ge (h : P.Ge (p+1) X) : P.r p X = 0 := by
  rw [r_eq, P.D_high (h (by linarith)), P.D_ge h, turnIm_add_one, add_neg_cancel]

lemma r_of_icc (i : P.Icc p (p+1) X) : P.r p X = turnIm p (P.Z X) := by
  rw [r_eq, P.D_ge i.1, P.D_low i.2, add_zero]

end OAI.NumberTheory.Langlands.Price
