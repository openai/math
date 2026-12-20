module
public import OAI.NumberTheory.ShaFiniteness.Fee.Suffix

/-!
# The ordinary fee is subsumed by a probe
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open NSA
variable {D : Script}

def Fee.Probe.flat (s : Stamp) : Fee.Probe D where
  N := 1
  block := iconst _ (std (0 : Fin 1))
  thinner := fun _ => some s
  A := 1
  B := 1
  extra := ∅
  okA := fun _ => ⟨Op.good_one, Op.pure_one⟩
  okB := fun _ => ⟨Op.good_one, Op.pure_one⟩
  okExtra := by simp
  inv₁ := mul_one _
  inv₂ := mul_one _

def Fee.p (f : Fee D) := f.probe.getD (.flat f.slot)

namespace Cabinet
variable (C : Cabinet D)

@[simp] theorem probe_flat (s : C.menu) :
    C.probe s (.flat s.val) = ⊥ := by simp [probe,web,Fee.Probe.flat,C.suffix_self]

@[simp] theorem extra_flat (s : C.menu) :
    C.extra s (.flat s.val) = C.ordinary s := by rw [extra,probe_flat,Bundle.price_bot,sub_zero]

theorem fee_eq_extra {f : Fee D} (h : f.Valid C.menu) :
    C.fee f = C.extra ⟨_,h.mem⟩ f.p := by
  rw [fee,dite_eq_left h,Fee.p]
  cases f.probe
  · exact (C.extra_flat ⟨_,h.mem⟩).symm
  · rfl

end Cabinet
end OAI.NumberTheory.ShaFiniteness
