module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.VarReal
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# The vertical axiom in arbitrary frame
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

open Entangle

abbrev Frame (M : ModeAlg) (ι κ : Type) := (ι → ℝ) →ₗ[ℝ] M.Probe κ

namespace Frame
variable {ι κ : Type} (p : Frame M ι κ)

def widen : Frame M (ι ⊕ κ) κ where
  toFun x := p (x ∘ .inl) + fun i => x (.inr i) • 1
  map_add' x y := by
    change p (_ + _) + _ = _
    rw [map_add, add_add_add_comm]
    congr 1
    ext i : 1
    exact add_smul _ _ _
  map_smul' r x := by
    change p (r • _) + _ = r • _
    rw [map_smul, smul_add]
    congr 1
    ext i : 1
    exact mul_smul _ _ _

lemma compact (x) : p.widen (Sum.elim x 0) = p x := by
  change p x + (fun _ => (0:ℝ) • _) = _
  ext i : 1; simp

variable [Fintype ι] [Fintype κ]

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype κ] in
lemma focus_eye [DecidableEq ι] : M.focus p 1 =
    ∑ i, M.square (p (Pi.single i 1)) := by
  simp [ModeAlg.focus, Matrix.one_apply]
  congr!

lemma full : M.Full p.widen := by
  classical
  have key (j : κ) : p.widen (Pi.single (.inr j) 1) = M.basis j := by
    rw [widen, LinearMap.coe_mk,AddHom.coe_mk]
    rw [show (Pi.single (Sum.inr j) 1 : _ → ℝ) ∘ (Sum.inl : ι → _) = 0 by
      ext; simp, map_zero, zero_add]
    ext i : 1
    by_cases h : i = j <;> simp [h,ModeAlg.basis]
  rw [M.full_iff, focus_eye, Fintype.sum_sum_type, add_comm]
  simp_rw [key, M.sum_square_basis]
  exact M.pd_one.add (M.psd_sum _ _ fun _ _ => M.psd_square _)

variable {I J : Type}

def pad (κ : Type) (X : Probes ι I) : Probes (ι ⊕ κ) I :=
  ⟨X.block, fun i => Sum.elim (X.col i) 0⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma test_pad [Fintype I] (X : Probes ι I) :
    M.focus p.widen (pad κ X).test = M.focus p X.test := by
  simp only [Probes.test, map_sum,pad]
  apply Finset.sum_congr rfl
  intro i _
  generalize X.block i = b
  fin_cases b
  · simp [p.compact]
  · simp

set_option backward.isDefEq.respectTransparency.types false in
lemma z_pad (X : Probes ι I) (Y : Probes ι J) (k) :
    M.focus p.widen ((pad κ X).z (pad κ Y) M.kappa k) =
      M.focus p (X.z Y M.kappa k) := by
  simp only [Probes.z, pad]
  split
  · generalize X.block k.1 = b
    fin_cases b
    · simp [M.focus_mix,p.compact]
    · simp
  · simp

end Frame

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

variable {X : C} {s : Sheet S X} {ι : Type} [Fintype ι]

def eyeIn (h : s.Valid) : S.CutIn s.r X := ⟨s.inc,h.monic,h.range⟩

abbrev expose (h : s.Valid) (p : Frame M ι s.slot) : Chart (Sb X) ι :=
  S.chart Booth.laws (eyeIn h) p

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Frame

lemma exposeAX (h : s.Valid) (p : Frame M ι s.slot) (hyp : S.RealAX Booth.laws) :
    AX (expose h p) M.kappa (S.chargeForm s.r p) := by
  have a := hyp s.r h.split (eyeIn h) p.widen p.full
  refine ⟨⟨a.coeff, ?_, ?_⟩, ?_⟩
  · intros; simp [Stage.chargeForm_apply]
  · intro A hA
    obtain ⟨q,e⟩ := Probes.exists_eq hA
    have f : (expose h p).d A = (expose h p.widen).d (pad _ q).test := by
      funext K
      simp only [Chart.d,expose,Stage.chart_deg,p.test_pad,e,M.focus_sym]
    rw [Chart.w,f]
    exact a.finite _ (pad _ q).mem
  intro I J _ _ Y Z K _ u r hu hr
  have e : (expose h p.widen).packet M.kappa (S.chargeForm s.r p.widen)
      (pad _ Y) (pad _ Z) = (expose h p).packet M.kappa (S.chargeForm s.r p) Y Z := by
    simp [Chart.packet,expose,Stage.chargeForm_apply,Probes.val,Stage.chart_deg,p.test_pad,p.z_pad]
  rw [← e]
  exact a.rect (pad _ Y) (pad _ Z) u r hu hr

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
