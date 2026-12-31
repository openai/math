module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StageDiag

import OAI.NumberTheory.Langlands.RankedLimit

/-! # Consequences of the diagonal-length theorem for two-input gaps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open ArithmeticIntersections Arith Filter TimeGroup
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J} {X : B.R.N}

def dGap (T : Tower B) (y i : J) (z : T.Z) (s : ℝ) (a b : (T.prod J).pred X) : ℝ :=
  gap ((T.diagRead y i z s).sp a) ((T.diagRead y i z s).sp b)

def rGap (T : Tower B) (y i : J) (z : T.Z) (a b : (T.prod J).pred X) : ℝ :=
  gap (T.residue y i z a) (T.residue y i z b)

namespace DiagLaws
variable (D : T.DiagLaws y i)
include D

theorem dGap_act (v : J → T.Z) (z : T.Z) (s : ℝ) (a b : (T.prod J).pred X) :
    T.dGap y i ((v y)⁻¹ * z * v i) (scale (v y) * s) (T.act v a) (T.act v b) =
      scale (v y) * T.dGap y i z s a b := by
  have h := fun (t : PPTrial (T.prod J).pred Empty X) => D.val_act v z s t id 0
  rw [dGap, dGap, gap_eq, gap_eq, mul_sub]
  exact congrArg₂ _ (h (.sup (.cut a) (.cut b))) (h (.cut b))

theorem dGap_reindex (f : J ↪ I) (z : T.Z) (s : ℝ) (a b : (T.prod J).pred X) :
    T.dGap (f y) (f i) z s (T.reindex f a) (T.reindex f b) =
      T.dGap y i z s a b := by
  have h := fun (t : PPTrial (T.prod J).pred Empty X) => D.val_reindex f z s t id 0
  rw [dGap, dGap, gap_eq, gap_eq]
  exact congrArg₂ _ (h (.sup (.cut a) (.cut b))) (h (.cut b))

theorem continuous_dGap (a b : (T.prod J).pred X) :
    Continuous fun p : T.Z × ℝ => T.dGap y i p.1 p.2 a b := by
  have h := fun (t : PPTrial (T.prod J).pred Empty X) =>
    (D.continuous_val t).comp
      (show Continuous fun p : T.Z × ℝ => (p.1, p.2, (fun _ => id), 0) by fun_prop)
  simp only [dGap, gap_eq]
  exact (h (.sup (.cut a) (.cut b))).sub (h (.cut b))

theorem continuous_rGap (a b : (T.prod J).pred X) :
    Continuous fun z => T.rGap y i z a b := by
  have h (x : (T.prod J).pred X) : Continuous fun z => T.residue y i z x :=
    (D.continuous_residue X).comp (continuous_id.prodMk continuous_const)
  exact continuous_gap.comp ((h a).prodMk (h b))

theorem dGap_short (a b : (T.prod J).pred X)
    {K : Set T.Z} (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      |T.dGap y i z s a b / s - T.rGap y i z a b| ≤ ε := by
  have h := fun (t : PPTerm (T.prod J).pred X) => D.short hK t id _ (half_pos hε)
  filter_upwards [h (.sup (.var a) (.var b)), h (.var b)] with s h₁ h₂ z hz
  rw [dGap, rGap, gap_eq, gap_eq, sub_div, sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (h₁ z hz) (h₂ z hz)).trans_eq (add_halves _))

theorem dGap_lift (hi : i ≠ y) {L : T.Level} {z z' : T.Z}
    (h : TimeGroup.map L.proj z = TimeGroup.map L.proj z')
    {a b : (T.prod J).pred X}
    (ha : (T.stages fun _ => L).mem a) (hb : (T.stages fun _ => L).mem b) (s) :
    T.dGap y i z s a b = T.dGap y i z' s a b := by
  let V (Y) := {x : (T.prod J).pred Y // (T.stages fun _ => L).mem x}
  have eq := fun (t : PPTrial V Empty X) =>
    D.val_lift hi h s t (·.val) (·.property) 0
  rw [dGap, dGap, gap_eq, gap_eq]
  exact congrArg₂ _ (eq (.sup (.cut ⟨a,ha⟩) (.cut ⟨b,hb⟩))) (eq (.cut ⟨b,hb⟩))

end DiagLaws

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
