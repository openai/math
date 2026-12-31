module

public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Law.Amp

/-!
# Battery ends suffice

A lemma for the §18 hypotheses dictionary: the whole-category external
condition reduces to a battery endomorphisms condition.
-/

public section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac
open Law

variable {A B : Ac.{0}} [Abel A] [Measured A] [Tensor A] [Abel B] [Measured B] [Tensor B]

/-- External approximation test. On any battery in B, for any finite list
of endomorphisms, the rank function on external linear tests is approximable
in finite coordinates by parallel arrows over A with source and target lengths
approaching 1. -/
@[expose] def BatteryEnds (j : TFun A B) : Prop :=
  ∀ X, len B X = 1 → ∀ n (f : Fin n → Mor X X),
    AdmissiblePort A 1 1 (port ⟨X,X,f⟩ j.toAF).2.2

namespace BatteryEnds

variable {n : ℕ}

omit [Abel A] [Measured A] [Tensor A] in
private lemma port_zero [TensorMeasured B] (p : Fmt B (Fin n)) (j : AF A B)
    (h : len B p.src = 0) : (port p j).2.2 = 0 := by
  funext q
  refine le_antisymm ((len B).rk_le_src _ |>.trans ?_) ((len B).rk_nonneg _)
  change len B (p.src ⊗ₒ _) ≤ 0
  rw [len_tObj,h,zero_mul]

omit [Abel A] [Measured A] [Tensor A] in
private lemma port_mul [TensorMeasured B] (p : Fmt B (Fin n)) (j : AF A B) (W : B) :
    port (p.map (tRight W)) j =
      (len B p.src * len B W, len B p.tgt * len B W,
        fun q => len B W * (port p j).2.2 q) := by
  refine Prod.ext (len_tObj ..) (Prod.ext (len_tObj ..) (funext fun q => ?_))
  exact observe_amp (AF.id B) j W ⟨n,p,q⟩

variable [TensorMeasured A]

private lemma scale {x y : ℝ} {r : Fmt A (Fin n) → ℝ}
    (h : AdmissiblePort A x y r) (W : A) :
    AdmissiblePort A (x * len A W) (y * len A W) (fun q => len A W * r q) := by
  let g (t : ℝ × ℝ × (Fmt A (Fin n) → ℝ)) :=
    (t.1 * len A W, t.2.1 * len A W, fun q => len A W * t.2.2 q)
  have : Continuous g := by unfold g; fun_prop
  refine closure_minimal ?_ (isClosed_closure.preimage this) h
  rintro _ ⟨p,rfl⟩
  exact subset_closure ⟨_,port_mul p _ W⟩

variable [TensorMeasured B] [AllLengths A] {j : TFun A B}

private lemma battery_test (h : BatteryEnds j) (hj : j.toAF.Scales 1)
    (X : B) (f : Fin n → Mor X X) :
    AdmissiblePort A (len B X) (len B X) (port ⟨X,X,f⟩ j.toAF).2.2 := by
  have xpos : 0 ≤ len B X := (len B).nonneg X
  let p : Fmt B (Fin n) := ⟨X,X,f⟩
  obtain ⟨W, hw⟩ := AllLengths.exists_len (C := A) _ xpos
  by_cases hzero : len B X = 0
  · refine subset_closure ⟨⟨W,W,fun _ => aid _⟩, Prod.ext hw (Prod.ext hw ?_)⟩
    exact (port_zero _ _ (hw.trans hzero)).trans (port_zero p j.toAF hzero).symm
  obtain ⟨V,hv⟩ := AllLengths.exists_len (C := A) _ (inv_nonneg.mpr xpos)
  have vm := (hj.len_eq V).trans hv
  have hv' : len B (X ⊗ₒ j V) = 1 := by rw [len_tObj,vm,mul_inv_cancel₀ hzero]
  have approx : AdmissiblePort A 1 1 (port (p.map (tRight (j V))) j.toAF).2.2 :=
    h _ hv' _ _
  rw [port_mul, vm] at approx
  simpa only [one_mul, hw, mul_inv_cancel_left₀ hzero] using scale approx W

open ActionA in
lemma iff_external [PortCriterion] (hj : j.toAF.Scales 1) :
    BatteryEnds j ↔ j.External := by
  constructor
  · intro h
    apply (PortCriterion.of_endo ((regular B).restrict j) _ (len B).respectsSplit ?_).realizable
    intro X n f
    rw [(len B).rk_aid]
    exact battery_test h hj X f
  · intro h X hx n f
    have t := PortCriterion.admissible h (⟨X,X,f⟩ : Fmt B (Fin n))
    rw [observe_mass] at t
    exact hx ▸ t

end BatteryEnds
end OAI.Probability.Langlands.Amal
