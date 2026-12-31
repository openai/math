module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.InverseAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ProfitTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Width-zero tilt comparison by slot switch

The switch iso removes ambiguity of the tilt profile for short slots
(`slot_tilt`). Here we only need it at unit multiplier. Also general
helpers for transferring uniform integrability by slope data.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof

open ArithmeticIntersections Arith
open scoped Ac

open Filter

section General

variable {R S : Arith} {I : Type}

private lemma at_left [Coherent R] (A : R.Bundle) :
    Tendsto (fun t => (A.tiltSup [] t).toReal + t * A.rank)
      atBot (nhds A.deg) := by
  have e : A.degree.total = A.deg := by
    apply EReal.coe_eq_coe_iff.mp
    rw [Degree.coe_total, Bundle.degree_apply, Bundle.d_top]
  simpa [Bundle.tiltSup_nil, Bundle.dPlus_eq_profit, e]
    using! A.degree.tendsto_profit_atBot

lemma deg_of_tilt [Coherent R] [Coherent S] {A : R.Bundle} {B : S.Bundle}
    (hr : A.rank = B.rank) (h : ∀ t, A.tiltSup [] t = B.tiltSup [] t) :
    A.deg = B.deg := by
  apply tendsto_nhds_unique (at_left A)
  simpa only [hr, h] using at_left B

variable {U : UFrame I} {R₁ R₂ : I → Arith} [∀ i, Coherent (R₁ i)]
  [∀ i, Coherent (R₂ i)] {A : ∀ i, (R₁ i).Bundle} {B : ∀ i, (R₂ i).Bundle}

lemma ui_of_tilt (hr : ∀ i, (A i).rank = (B i).rank)
    (h : ∀ i t, (A i).tiltSup [] t = (B i).tiltSup [] t) (hu : UI U B) :
    UI U A := by
  have hd := fun i => deg_of_tilt (hr i) (h i)
  exact ⟨by simpa only [hr] using hu.rank,
    by simpa only [h] using hu.upper,
    by simpa only [h, hr, hd] using hu.lower⟩

lemma ui_fixed_tilt (r : ℝ) (f : ℝ → EReal) (hr : ∀ i, (A i).rank = r)
    (h : ∀ i t, (A i).tiltSup [] t = f t) : UI U A := by
  obtain ⟨j⟩ := (Eventually.of_forall (f := U.f) (fun i => True.intro)).exists
  exact ui_of_tilt (fun i => (hr i).trans (hr j).symm)
    (fun i t => (h i t).trans (h j t).symm) (UI.const U (A j))

end General

open Slot

variable {b : Base} [b.Valid] {L : ℝ} {A B : ETape b.P L}

private lemma slot_plus {τ : Terrain} {s : System τ b.P b.P L}
    (h : s.Laws) (hB : B.Valid) (hb : B.mult = 1) (X : Box L) (t : ℝ) :
    ((plus b.P s.m (s.N B) A).S X 0).tiltSup [] t = (A.S X 0).tiltSup [] t := by
  change ((s.N B).tensor (s.m.bundle (A.S X 0))).tiltSup [] t = _
  refine Eq.trans ?_ (h.strong (A.S X 0) [] t)
  simp only [List.map_nil, Bundle.tiltSup_nil, Bundle.dPlus_eq_profit]
  rw [(h.neutral hB).profit_tensor_left, h.rank hB, hb, one_mul]

lemma slot_tilt [SystemAPI] (hA : A.Valid) (hB : B.Valid)
    (ha : A.mult = 1) (hb : B.mult = 1)
    {X : Box L} (hx : X.band.len < L) (t : ℝ) :
    (A.S X 0).tiltSup [] t = (B.S X 0).tiltSup [] t := by
  let τ : Terrain := {
    L := L / 2
    L_pos := half_pos hA.pos
    L_le := (half_lt_self hA.pos).le.trans hA.short
    good := Set.univ
    good_cofinite := by simp
    N := 1
    N_pos := Nat.one_pos }
  have hτ : 2 * τ.L = L := by dsimp [τ]; ring
  obtain ⟨s,h⟩ := SystemAPI.exists_system b τ L hτ.le ⟨A,hA⟩
  rw [← slot_plus h hB hb (A := A), ← slot_plus h hA ha (A := B)]
  exact (Bundle.tiltSup_iso _ _ (s.swap hA hB ⟨X,hτ.symm ▸ hx⟩) [] t).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof
