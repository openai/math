module

public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.IndepPair
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.PairLayer
import Mathlib.Tactic.Linarith

/-!
# Lower bound from coverage by rectangles

To control negative tails of a layer integral. If at each of finitely
many labels covering a base the cut contains a rectangle covering fraction
k of that label, and HN comes from the base, then degree(cut) ≤ k·total
(assuming degree always nonpositive).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open MeasureTheory

variable {L M N : Type*} [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
  (P : IndepPair L M N)

/-- Extend a base by one label. -/
private theorem seed (a : L) {b : L} {x : M} {y : N} (h : P.rect b x ≤ y)
    {k : ℝ} (hx : k ≤ rk x) :
    k * (rk (a ⊔ b) - rk a) ≤ rk (y ⊓ P.left (a ⊔ b)) - rk (y ⊓ P.left a) := by
  have eq : (y ⊓ P.left a) ⊓ P.rect b x = P.rect (a ⊓ b) x := by
    rw [inf_comm y, inf_assoc, inf_eq_right.mpr h]
    simp [IndepPair.rect, inf_assoc]
  have le : (y ⊓ P.left a) ⊔ P.rect b x ≤ y ⊓ P.left (a ⊔ b) := by
    rw [map_sup]
    exact le_inf (sup_le inf_le_left h) (sup_le_sup inf_le_right inf_le_left)
  have v := rk_sup_add_rk_inf (y ⊓ P.left a) (P.rect b x)
  rw [eq, P.rk_rect, P.rk_rect] at v
  apply (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (rk_mono le_sup_left))).trans
  linarith only [congrArg (rk x * ·) (rk_sup_add_rk_inf a b), v, rk_mono le]

private theorem close {ι : Type*} [Fintype ι] {k : ℝ} {b : ι → L}
    (cover : (⨆ i, b i) = ⊤) {y : N}
    (hy : ∀ i, ∃ x : M, k ≤ rk x ∧ P.rect (b i) x ≤ y) (a : L) :
    k * (rk (⊤ : L) - rk a) ≤ rk y - rk (y ⊓ P.left a) := by
  classical
  have aux (s : Finset ι) :
      let z := a ⊔ s.sup b
      k * (rk z - rk a) ≤ rk (y ⊓ P.left z) - rk (y ⊓ P.left a) := by
    dsimp only
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨x, hx, xy⟩ := hy i
      rw [Finset.sup_insert, sup_comm (b i), ← sup_assoc]
      linarith only [ih, seed P (a ⊔ s.sup b) xy hx]
  simpa only [Finset.sup_univ_eq_iSup, cover, sup_top_eq, map_top, inf_top_eq] using aux Finset.univ

variable [CutOK N]

theorem mist {ι : Type*} [Finite ι] {b : ι → L} (cover : (⨆ i, b i) = ⊤)
    (m : rk (⊤ : M) = 1) (D : Degree N) (nonpos : ∀ y, D y ≤ 0)
    (cyl : ∀ t, ∃ a, D.hn.ge t = P.left a)
    {y : N} {k : ℝ} (hy : ∀ i, ∃ x : M, k ≤ rk x ∧ P.rect (b i) x ≤ y) :
    D y ≤ ↑(k * D.total) := by
  let := Fintype.ofFinite ι
  obtain ⟨hi, hv⟩ := Score.pair_ind_by_layer D.hn_l1 y
  obtain ⟨mi, mv⟩ := Score.mean_by_layer D.hn_l1
  apply (D.le_pair_hn y).trans
  rw [EReal.coe_le_coe_iff, hv, ← D.mean_hn, mv, ← integral_const_mul]
  apply integral_mono hi (mi.const_mul k)
  intro t
  by_cases h : t ≤ 0
  · obtain ⟨a, e⟩ := cyl t
    simp only [ite_eq_left h, e, P.rk_top, P.rk_left, m, mul_one]
    linarith only [close P cover hy a]
  · have hn := (D.hn_le_constant_iff 0).mpr (by simpa using nonpos)
    have e : D.hn.ge t = ⊥ := by
      apply bot_unique
      simpa [Score.ge_constant, h] using hn t
    simp [e, h]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
