module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Latch
public import OAI.NumberTheory.Langlands.Stock.Tight
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankPad

/-!
# Inputs to latch and duel via inert stock and spreading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open LatticeModifications.Pair

namespace Stock

variable {S : Ac.{0}} [Tensor S] [Abel S] {T : Store} {w : Stock S T}

lemma Inert.latch (hi : w.Inert) : Latch w.stored := by
  intro X Y f hf
  have e (m) : (w.ctrl.run m).wireSb f.range = f.range := by
    conv_lhs => rw [← Mor.push_top, RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top, Mor.push_top]
    exact hf m
  exact hi.sub (fun {m n} _ => (e m).trans (e n).symm)

variable [Measured S] [w.Sound] {K : Ac.{0}} [Tensor K] {i : TFun K S}

lemma Tight.releases (h : w.Tight i) (sc : w.F.Scales 1) : Releases w.A := by
  intro X Y α
  obtain ⟨B,u,b,_,f⟩ := h.spread (fun _ : Unit => α) T.bank_top
    (fun _ => w.stored.supports_top _)
  refine ⟨i B, ?_, u, f ()⟩
  exact (sc.len_eq _).symm.trans ((w.len_eq _).trans b)

end Stock


namespace LatticeModifications.Pair

lemma stepBank.padded {I : Type} (U : UFrame I) (A : I → Ac.{0})
    [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
    [∀ i, TensorMeasured (A i)] [Serre.Available.{0}] [∀ i, AllLengths (A i)] :
    Bank.Padded (stepBank U A) where
  push f g _ _ h := stepBank.push h f g
  swap := stepBank.swap
  pad {X Y v e} B hb := by
    simpa only [hb, one_mul] using
      stepBank.right_iff (W := v) (e := e) (D := B) (hb.symm ▸ zero_lt_one)

end LatticeModifications.Pair
end OAI.NumberTheory.Langlands
