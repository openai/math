module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Brace
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Distinct.BraceTensor

/-!
# Sew up local twists

The fork obtained by patching the hot register realizes the padded
references on all three larger registers of the stock, hence e.g.
the latch fits provided it fixes the local references.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith} [LMS.CompletionTheory.{0}]

/-- Local input: a point in the hot register. -/
structure Pin (v : R.Place) (r : Regs finiteKit.groupoid R) (P : Stock) where
  hot : v.system (r.row P.Hot)

namespace Pin

variable {v : R.Place} {r : Regs finiteKit.groupoid R} {P : Stock} (z : Pin v r P)

def core : v.system (r.row P.core) :=
  v.system.act (r.mulIso P.Hot P.Rest) (v.system.mul z.hot 0)

def full : v.system (r.row P.full) :=
  v.system.act (r.mulIso P.core P.Fresh) (v.system.mul z.core 0)

def double : v.system (r.row (P.core.prod P.core)) :=
  v.system.act (r.mulIso P.core P.core) (v.system.mul z.core z.core)

end Pin

variable {ι : Type} [Fintype ι] {p : ι → R.Place}
variable {r : Regs finiteKit.groupoid R} {P : Stock} (z : ∀ i, Pin (p i) r P)

/-- Fork sewn from local inputs. -/
def sew : Fork r P where
  hot := (brace p (r.row P.Hot) (fun i => (z i).hot)).represented.choose

theorem sew_hot :
    (sew z).hot.bundle.form = brace p (r.row P.Hot) (fun i => (z i).hot) :=
  Form.form_rep _

variable [FormComplete R] (hp : Distinct p)
include hp

theorem Distinct.sew_core :
    (sew z).core.form = brace p (r.row P.core) (fun i => (z i).core) := by
  unfold Fork.core
  rw [← Bundle.reframe_form, ← Bundle.tensor_form, sew_hot]
  unfold Pin.core
  erw [hp.brace_act, hp.brace_mul]
  rw [show (fun i => (0 : (p i).system (r.row P.Rest))) = 0 from rfl, hp.brace_zero]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem Distinct.sew_full :
    (sew z).full.form = brace p (r.row P.full) (fun i => (z i).full) := by
  unfold Fork.full
  rw [← Bundle.reframe_form, ← Bundle.tensor_form, hp.sew_core]
  unfold Pin.full
  rw [hp.brace_act, hp.brace_mul]
  rw [show (fun i => (0 : (p i).system (r.row P.Fresh))) = 0 from rfl, hp.brace_zero]
  rfl

theorem Distinct.sew_double :
    (sew z).double.form = brace p (r.row _) (fun i => (z i).double) := by
  unfold Fork.double
  erw [← Bundle.reframe_form, ← Bundle.tensor_form, hp.sew_core]
  unfold Pin.double
  rw [hp.brace_act, hp.brace_mul]
  rfl

theorem Distinct.sew_latch
    (g : Lab.Gate (P.core.prod P.core) (P.core.prod P.core))
    (fix : ∀ i, (p i).system.act (r.iso g) (z i).double = (z i).double) :
    (sew z).double.Fits (sew z).double (r.iso g).bdlGen := by
  have h : (sew z).double.form.reframe (r.iso g).bdlGen = (sew z).double.form := by
    rw [hp.sew_double, ← hp.brace_act]
    simp_rw [fix]
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at h
  exact ⟨h.1, h.2⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
