module

public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaAV.SF.Jets.Drive
public import Mathlib.Algebra.Ring.Action.ConjAct

/- Modified from ShaFiniteness.Jets.Turn; see also credits in ShaFiniteness. -/

/-!
## Twisting comparisons

Conjugation by the controlled shift is an automorphism. It doesn't
change bands or overflow. It fixes pure operators diagonal in the
grid index.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

private lemma shift_control {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {X : Op S K G} (hp : X.Pure)
    {a b : S ⟶ᵢ fixed G} (h : ∀ i j g, X.coeff i j g ≠ 0 → a j = b i) :
    X * Op.control a = Op.control b * X := by
  apply Op.ext
  intro i j g
  rw [Op.coeff_mul_control, Op.coeff_control_mul]
  by_cases e : a j = b i
  · rw [e]
    by_cases f : g = b i
    · simp [f]
    rw [Op.pure_iff.mp hp _ _ _ (by simpa [mul_inv_eq_one] using f),
      Op.pure_iff.mp hp _ _ _ (by simpa [inv_mul_eq_one] using Ne.symm f)]
  · have hx g : X.coeff i j g = 0 := by_contra (fun ne => e (h i j g ne))
    simp [hx]

namespace WorkshopV
variable (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena) (l : LayoutV u M)
    (S : SwitchV D.arena M) (i : u.Index) {X : D.script.R}

def turn : D.script.R ≃+* D.script.R :=
  let h := W.bend_unit l S i
  MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct
    (⟨Ring.inverse (W.bend l S i), _, Ring.inverse_mul_cancel _ h,
      Ring.mul_inverse_cancel _ h⟩ : D.script.Rˣ))

lemma turn_apply : W.turn l S i X = Ring.inverse (W.bend l S i) * X * W.bend l S i := rfl

lemma turn_raw (P a) : W.turn l S i (W.raw F i P a) = W.term F l S i P a := rfl

lemma turn_testF (t : u.Γ) :
    W.turn l S none (W.frameF J t).raw = W.testF J l (S.β none) t := by
  rw [turn_apply,bend_inv,testF,ArchKitV.torTest,Op.inflate_mul,Op.inflate_mul]; rfl

lemma turn_testO (i : Fin u.cap) (axis : Fin u.dim) :
    W.turn l S (some i) (W.frameO J i axis).raw = W.testO J l i (S.β (some i)) axis := by
  rw [turn_apply,bend_inv,testO,ArchKitV.formalTest,Op.inflate_mul,Op.inflate_mul,
    ← Op.inflate_subport,← Op.inflate_subport,both_fst]
  rfl

lemma turn_overflow (h : OverflowV W X) : OverflowV W (W.turn l S i X) := by
  intro x y g he
  rw [turn_apply, bend_inv, bend, twistV, twistV, Op.inflate_control,Op.inflate_control,
    Op.coeff_mul_control, Op.coeff_control_mul] at he
  exact h _ _ _ he

lemma turn_shift (hp : X.Pure) (f : Gate)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      ★[a := ifst (W.station i x),b := ifst (W.station i y)](S.gatesV l i b = S.gatesV l i a * f)) :
    W.turn l S i X = X * Op.gate f := by
  have hs : X * W.bend l S i = W.bend l S i * Op.gate f * X := by
    rw [bend,twistV,Op.inflate_control, ← Op.control_const,Op.control_mul]
    apply shift_control hp
    intro x y g he
    have k := h x y g he
    standardize with k
    exact k
  rw [turn_apply, mul_assoc,hs,mul_assoc,← mul_assoc,
    Ring.inverse_mul_cancel _ (W.bend_unit ..), one_mul, (hp.commute _).eq]

lemma turn_fixed (hp : X.Pure)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      ifst (W.station i x) = ifst (W.station i y)) : W.turn l S i X = X := by
  rw [W.turn_shift l S i hp 1, Op.gate_one,mul_one]
  intro x y g he
  have k := h _ _ _ he
  standardize with k
  rw [k, mul_one]

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
