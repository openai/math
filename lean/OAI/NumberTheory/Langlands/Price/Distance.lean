module

public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Distance between prices

To package continuity statements. We simultaneously control phase
displacement, log mass ratios, and charge error measured relative to mass.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open scoped ENNReal

variable {C : TriCat.{0}} {P Q R : Price C} {a b : ℝ}

lemma Disp.refl (P : Price C) : P.Disp P 0 :=
  ⟨fun _ _ h => by simpa, fun _ _ h => by simpa⟩

lemma Disp.symm (h : P.Disp Q a) : Q.Disp P a := by
  constructor
  · intro p X x
    apply P.high_of_orth
    intro Y y
    exact Q.orth x (by simpa using h.low y)
  · intro p X x
    apply P.low_of_orth
    intro Y y
    exact Q.orth (by simpa using h.high y) x

lemma Disp.trans (h : P.Disp Q a) (g : Q.Disp R b) : P.Disp R (a+b) :=
  ⟨fun _ _ x => by rw [← sub_sub]; exact g.high (h.high x),
    fun _ _ x => by rw [← add_assoc]; exact g.low (h.low x)⟩

lemma Disp.mono (h : P.Disp Q a) (le : a ≤ b) : P.Disp Q b :=
  ⟨fun _ _ x => Q.high_mono (h.high x) (by linarith),
    fun _ _ x => Q.low_mono (h.low x) (by linarith)⟩

/-- Uniform charge error measured against `P`. -/
@[expose] def Error (P : Price C) (W : C → ℂ) (ε : ℝ) : Prop :=
  ∀ X, ‖W X - P.Z X‖ ≤ ε * P.mass X

lemma Error.trans {W : C → ℂ} (h : P.Error Q.Z a) (k : Q.Error W b)
    {c : ℝ} (le : ∀ X, Q.mass X ≤ c * P.mass X) (hb : 0 ≤ b) :
    P.Error W (a + b*c) := by
  intro X
  calc ‖W X - P.Z X‖
    _ ≤ ‖W X - Q.Z X‖ + ‖Q.Z X - P.Z X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ b * (c * P.mass X) + a * P.mass X :=
      add_le_add ((k X).trans (mul_le_mul_of_nonneg_left (le X) hb)) (h X)
    _ = _ := by ring

/-- The distance is at most the given number. -/
structure Close (P Q : Price C) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  disp : P.Disp Q d
  mass (X) : Q.mass X ≤ Real.exp d * P.mass X
  error : P.Error Q.Z (Real.exp d - 1)
  mass' (X) : P.mass X ≤ Real.exp d * Q.mass X
  error' : Q.Error P.Z (Real.exp d - 1)

lemma Close.refl (P : Price C) : P.Close P 0 :=
  ⟨le_rfl, Disp.refl P, by simp, by simp [Error], by simp, by simp [Error]⟩

lemma Close.symm (h : P.Close Q a) : Q.Close P a :=
  ⟨h.nonneg, h.disp.symm, h.mass', h.error', h.mass, h.error⟩

private lemma trans_mass (h : P.Close Q a) (k : Q.Close R b) (X) :
    R.mass X ≤ Real.exp (a+b) * P.mass X := by
  rw [add_comm, Real.exp_add, mul_assoc]
  exact (k.mass X).trans (mul_le_mul_of_nonneg_left (h.mass X) (Real.exp_pos _).le)

private lemma trans_error (h : P.Close Q a) (k : Q.Close R b) :
    P.Error R.Z (Real.exp (a+b) - 1) := by
  rw [Real.exp_add, show Real.exp a * Real.exp b - 1 =
    Real.exp a - 1 + (Real.exp b - 1) * Real.exp a by ring]
  exact h.error.trans k.error h.mass (sub_nonneg.mpr (Real.one_le_exp k.nonneg))

lemma Close.trans (h : P.Close Q a) (k : Q.Close R b) : P.Close R (a+b) :=
  ⟨add_nonneg h.nonneg k.nonneg, h.disp.trans k.disp, trans_mass h k, trans_error h k,
    fun X => by rw [add_comm]; exact trans_mass k.symm h.symm X,
    by rw [add_comm]; exact trans_error k.symm h.symm⟩

@[expose] noncomputable def distAux (P Q : Price C) : ℝ≥0∞ :=
  ⨅ a, ⨅ _ : P.Close Q a, ENNReal.ofReal a

lemma distAux_le (h : P.Close Q a) : distAux P Q ≤ ENNReal.ofReal a :=
  iInf₂_le a h

noncomputable instance : PseudoEMetricSpace (Price C) where
  edist := distAux
  edist_self P := le_antisymm (by simpa using distAux_le (Close.refl P)) zero_le
  edist_comm P Q := le_antisymm
    (le_iInf₂ fun _ h => distAux_le h.symm)
    (le_iInf₂ fun _ h => distAux_le h.symm)
  edist_triangle P Q R := by
    unfold distAux
    simp only [ENNReal.add_iInf]
    simp only [ENNReal.iInf_add]
    refine le_iInf₂ fun a h => le_iInf₂ fun b k => ?_
    exact (distAux_le (k.trans h)).trans ENNReal.ofReal_add_le

lemma Close.edist_le (h : P.Close Q a) : edist P Q ≤ ENNReal.ofReal a :=
  distAux_le h

lemma edist_lt_iff {r : ℝ≥0∞} : edist P Q < r ↔ ∃ a, P.Close Q a ∧ ENNReal.ofReal a < r := by
  change distAux P Q < r ↔ _
  simp [distAux, iInf_lt_iff]

end OAI.NumberTheory.Langlands.Price
