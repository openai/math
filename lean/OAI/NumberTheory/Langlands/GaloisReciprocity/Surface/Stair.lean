module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Age
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.BasicEnergy
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# The untwisted cost of layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

open Filter
open scoped RankMetric

variable {K : Sky} {S : Static} {F : Surface K S}
  {X Y : Shape K} {A : Alphabet}

/-- A staircase cut (the usable description of `F.layer`). -/
def stair (F : Surface K S) (X : Shape K) (d : S.Flag A) : (F.slot X).Cut A :=
  ⨆ t, F.early X t ⊓ (F.slot X).st (d.ge t)

namespace Stair

open Topology.Langlands

theorem mono_st (W : Screen S) (A) : Monotone (W.st (A := A)) :=
  fun x y e ↦ inf_eq_left.mp ((W.st_inf x y).symm.trans (congrArg _ (inf_eq_left.mpr e)))

/-- Submodular telescoping for staircases of rectangles. -/
private theorem bill_staircase {ι : Type*} [LinearOrder ι]
    {W : Screen S} (f : Fee W) (p : ι → W.Cut A) (d : ι → S.Cut A)
    (hp : Monotone p) (hd : Antitone d)
    (β : ι → ℝ)
    (hb : ∀ i c, f.bill (p i ⊓ W.st c) = ↑(β i * rk c : ℝ))
    {m : ℝ} (hm : 0 ≤ m) (he : ∀ i, β i ≤ m) :
    f.bill (⨆ i, p i ⊓ W.st (d i)) ≤ m := by
  let v i := p i ⊓ W.st (d i)
  apply EReal.neg_le.mpr
  let := Ranked.metricSpace (W.Cut A)
  refine ((f.degree A).upperSemicontinuous.isClosed_preimage (-↑m)).mem_of_tendsto
    (tendsto_finset_sup v) ?_
  refine Eventually.of_forall (fun s ↦ EReal.neg_le.mpr ?_)
  suffices ∃ c : S.Cut A, s.sup v ≤ W.st c ∧ f.bill (s.sup v) ≤ ↑(m * rk c : ℝ) ∧
      ∀ i, (∀ j ∈ s, i < j) → c ≤ d i ∧ p i ⊓ W.st c ≤ s.sup v by
    obtain ⟨c, _, le, _⟩ := this
    exact le.trans (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_right hm
      ((rk_mono le_top).trans (by rw [S.rk_top, S.rank_eq]))))
  induction s using Finset.induction_on_min with
  | empty => exact ⟨⊥, by simp⟩
  | insert i s hi ih =>
    obtain ⟨c, les, bill, h⟩ := ih
    obtain ⟨lec, cp⟩ := h i hi
    have lec' := mono_st W A lec
    rw [Finset.sup_insert]
    refine ⟨d i, sup_le inf_le_right (les.trans lec'), ?_, fun j hj ↦ ?_⟩
    · have overlap : v i ⊓ s.sup v = p i ⊓ W.st c :=
        le_antisymm (inf_le_inf inf_le_left les) (le_inf (inf_le_inf_left _ lec') cp)
      have sub := f.bill_submod (v i) (s.sup v)
      rw [overlap, hb, hb] at sub
      apply (EReal.addLECancellable_coe (β i * rk c)).add_le_add_iff_right.mp
      refine (sub.trans (add_le_add le_rfl bill)).trans ?_
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [mul_nonneg (sub_nonneg.mpr (he i)) (sub_nonneg.mpr (rk_mono lec))]
    · have le := (hj i (Finset.mem_insert_self ..)).le
      exact ⟨hd le, (inf_le_inf_right _ (hp le)).trans le_sup_left⟩

theorem early_mono (hf : F.SlotLaw) (X) (A) : Monotone (F.early X (A := A)) := by
  intro t u h
  have e : (X.head t).Starts (X.head u) := Eventually.of_forall fun z ↦ by
    rw [Shape.thick_head, Shape.thick_head]
    exact mul_le_mul_of_nonneg_right
      (max_le_max (min_le_min h le_rfl) le_rfl) (X.thick.nonneg z)
  dsimp only [Surface.early]
  rw [hf.into_trans e (X.head_starts u)]
  exact hf.into_mono _ le_top

theorem early_rect (hf : F.SlotLaw) (X : Shape K) (t : ℝ) (c : S.Cut A) :
    F.early X t ⊓ (F.slot X).st c =
      F.into (X.head_starts t) ((F.slot (X.head t)).st c) := by
  rw [Surface.early, ← hf.into_crop, Beam.cut_st]

theorem regular_head (he : K.BasicEnergy) (hx : X.Regular) (t : ℝ) :
    (X.head t).Regular :=
  he.regular_smul _ hx

private theorem energy_head_le (he : K.BasicEnergy) (X : Shape K) (t : ℝ) :
    (X.head t).energy ≤ X.energy := by
  simp only [Shape.energy, Shape.head, he.smul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal]
  refine mul_le_of_le_one_left ENNReal.toReal_nonneg
    (pow_le_one₀ (by positivity) ?_)
  exact max_le (min_le_right ..) zero_le_one

end Stair

open Stair in
theorem SlotLaw.bill_stair (hf : F.SlotLaw) (he : K.BasicEnergy) (hx : X.Regular) (d : S.Flag A) :
    (F.fee X).bill (stair F X d) ≤ ↑(X.energy + X.otherMass * X.mass : ℝ) := by
  refine bill_staircase _ _ _ (early_mono hf X A) d.ge_antitone
    (fun t ↦ (X.head t).energy + X.spread (X.head t) * (F.slot (X.head t)).rank) ?_
    (add_nonneg X.energy_nonneg (mul_nonneg X.otherMass_nonneg X.mass_nonneg)) ?_
  · intro t c
    rw [early_rect hf, hf.bill_into (X.head_starts t) rfl (regular_head he hx t) hx,
      Fee.bill_st, Screen.rk_st, hf.fee_total (regular_head he hx t), ← EReal.coe_add]
    congr 1
    ring
  · intro t
    rw [Shape.spread, mul_assoc, hf.mul_slot_rank]
    exact add_le_add (energy_head_le he X t)
      (mul_le_mul (sub_le_self _ (X.head t).otherMass_nonneg)
        ((X.head_starts t).mass rfl) (X.head t).mass_nonneg X.otherMass_nonneg)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
