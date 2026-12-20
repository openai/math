module

public import OAI.NumberTheory.ShaAV.SF.Assembly.MeterAux
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

/- Modified from ShaFiniteness.Assembly.Geometry; see also credits in ShaFiniteness. -/

/-!
# Blocks, invariance and orthogonality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)
variable {q : V → Fin u.d → u.Γ} {l : LayoutV u (WordV u n k)} {e : Fin u.d → ℤ}
variable (hb : ∀ v, Balanced (tagsV (q v) e ∘ l.mark))
include hb

lemma ch_testRV (v) : s.meter.Ch l.mark.bits (testRV s q l e v) :=
  (s.meter.ch_read (hb v) (l.mark.dep.map _)).dil _

lemma shift_testRV (f : WordV u n k → u.Γ) (v) :
    s.meter.act (l.shift f) (testRV s q l e v) = testRV s q l e v := by
  unfold testRV
  rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read _ (hb v) (hb v) (by simp)]

lemma invariant_leafV (τ a) :
    Invariant s.meter (movesV l τ) (s.leaf (testRV s q l e) a) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [Site.leaf, Meter.act, gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q => dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act, gateAct_dil, ← Meter.act, shift_testRV s hb]

variable {s} (T : TensorModel s)

include T in
lemma orthogonal_leafV (a) :
    pair (s.leaf (testRV s q l e) a) (signalV s l) = 0 := by
  have h : T.block.On l.mark.bits (s.leaf (testRV s q l e) a) :=
    (T.price_on (fun v => (ch_testRV s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signalV ..)), len_signalV, mul_zero]

lemma invariant_phiV (τ) :
    Invariant s.meter (movesV l τ) (T.phi (testRV s q l e)) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testRV s hb]

end Assembly
end OAI.NumberTheory.ShaFiniteness
