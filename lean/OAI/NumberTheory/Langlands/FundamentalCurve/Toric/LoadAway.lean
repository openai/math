module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf

/-!
# Making loads away from the charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [Coherent R] {A B : R.Bundle}
variable {ι : Type} {p : ι → R.Place}

lemma loadsAway (a : A.Neutral) {f : Mor A.gen B.gen}
    {D : R.Twist} (h : A.Budget B f D) (hd : ∀ i, D.Away (p i))
    {w : ∀ i, Wall (p i) B} {foot : ∀ i, (w i).Block → Prop}
    (localize : ∀ i, ∃ m,
      m ≫ₐ (deck (p i)).map (B.grow (hd i).nonneg) = (deck (p i)).map h.lift ∧
      ∀ q, ¬foot i q → m ≫ₐ (w i).row q = 0) :
    Loads w foot f.range D.deg := by
  have h' : (A.twist (-D)).Integral B f := by
    rwa [← Bundle.budget_zero, Bundle.budget_twist_left, zero_sub, neg_neg]
  refine ⟨_, h'.lift, _, ?_, le_rfl, by rw [h'.map_lift], ?_⟩
  · rw [Bundle.hn_twist, Bundle.hn_eq_zero.mpr a]
    simp
    change (Score.constant 0).addConst _ = _
    ext t : 2
    simp [show t + D.deg ≤ 0 ↔ t ≤ -D.deg by constructor <;> intro <;> linarith]
  intro i q far
  obtain ⟨m,r,k⟩ := localize i
  have s : (A.twist (-D)).Integral A (aid _) :=
    Bundle.budget_zero.mp ((A.from_twist _).mono (neg_nonpos.mpr (hd i).nonneg))
  have e : h'.lift ≫ₐ B.grow (hd i).nonneg = s.lift ≫ₐ h.lift := by
    apply (A.twist (-D)).map_injective
    rw [Bundle.map_seq _ B, Bundle.map_seq _ A, h'.map_lift, Bundle.map_grow,
      s.map_lift, h.map_lift, Mor.seq_aid, Mor.aid_seq]
  have e' : (deck (p i)).map h'.lift = (deck (p i)).map s.lift ≫ₐ m := by
    refine ((hd i).iso B (-1) 1).monic.cancel.mp ?_
    rw [Mor.seq_assoc, r, ← AF.map_seq, ← AF.map_seq, e]
  rw [e', Mor.seq_assoc, k q far, Mor.seq_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
