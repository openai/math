module

public import OAI.NumberTheory.ShaFiniteness.Assembly.MeterAux
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

/-!
# Blocks, invariance and orthogonality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)
variable {q : V → Fin u.d → u.Γ} {l : Layout u (Word u n k)} {e : Fin u.d → ℤ}
variable (hb : ∀ v, Balanced (tags (q v) e ∘ l.mark))
include hb

lemma ch_testR (v) : s.meter.Ch l.mark.bits (testR s q l e v) :=
  (s.meter.ch_read (hb v) (l.mark.dep.map _)).dil _

lemma shift_testR (f : Word u n k → u.Γ) (v) :
    s.meter.act (l.shift f) (testR s q l e v) = testR s q l e v := by
  unfold testR
  rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read _ (hb v) (hb v) (by simp)]

lemma invariant_leaf (τ a) :
    Invariant s.meter (moves l τ) (s.leaf (testR s q l e) a) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [Site.leaf, Meter.act, gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q => dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act, gateAct_dil, ← Meter.act, shift_testR s hb]


variable {s} (T : TensorModel s)

include T in
lemma orthogonal_testR (v) :
    pair (testR s q l e v) (signal s l) = 0 := by
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    (T.ch_on (ch_testR s hb v)) (T.ch_on (ch_signal ..)), len_signal, mul_zero]

include T in
lemma orthogonal_leaf (a) :
    pair (s.leaf (testR s q l e) a) (signal s l) = 0 := by
  have h : T.block.On l.mark.bits (s.leaf (testR s q l e) a) :=
    (T.price_on (fun v => (ch_testR s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signal ..)), len_signal, mul_zero]

lemma invariant_phi (τ) :
    Invariant s.meter (moves l τ) (T.phi (testR s q l e)) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testR s hb]

end Assembly
end OAI.NumberTheory.ShaFiniteness
