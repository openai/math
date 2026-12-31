module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SubFrame
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Reduction of tilt inequality from an interval to a whole bundle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Tilt

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (C S : R.Bundle)

def WholeBound : Prop :=
  ∀ {X h Y Z a b N r}, 0 ≤ h →
    (∀ v : S.Cut, rk (X ⊓ (tLeft C.gen).sub v) ≤ h * rk v) →
    Penalty C Y Z a b N r →
    let cost := a * dist X ((tRight S.gen).sub Y) + b * dist X ((tRight S.gen).sub Z)
    (∀ {M t : ℝ}, (∀ v, S.d v ≤ ((M + t * rk v : ℝ) : EReal)) →
      (C.tensor S).d X ≤ ((cost + N * rk (⊤ : S.Cut) + h * M + (r + t) * rk X : ℝ) : EReal)) ∧
    (rk X = h * rk (⊤ : S.Cut) →
      (C.tensor S).d X ≤ ((cost + N * rk (⊤ : S.Cut) + h * S.deg + r * rk X : ℝ) : EReal))

variable (p q : S.Cut)

theorem boundTilt_of_whole (hw : ∀ T, WholeBound C T) : BoundTilt C S p q := by
  intro X h Y Z a b N r cap pen
  obtain ⟨T, F, rfl, rfl⟩ := Bundle.SubFrame.exists_subFrame cap.lo cap.hi cap.le
  obtain ⟨x, rfl⟩ := (F.left C).exists_up (X := X)
    (by rw [F.left_bot]; exact cap.xlo) (by rw [F.left_top]; exact cap.xhi)
  have hx (v : T.Cut) : rk (x ⊓ (tLeft C.gen).sub v) ≤ h * rk v := by
    have hb := cap.bound (F.up v) (F.up_mono bot_le) (F.up_mono le_top)
    rwa [F.rk_sub, ← F.left_bot, ← F.left_up, ← (F.left C).up_inf, (F.left C).rk_sub] at hb
  have e (y) : cylGrade C S (F.up ⊥) (F.up ⊤) y =
      (F.left C).up ((tRight T.gen).sub y) := (F.left_cyl ..).symm
  obtain ⟨hb, hd⟩ := hw T cap.nonneg hx pen
  simp only [e, (F.left C).dist_up, ← F.left_bot, (F.left C).rk_sub,
    (F.left C).d_sub, F.rk_sub, F.deg_sub]
  refine ⟨fun {M t} budget => hb fun v => ?_, hd⟩
  have h := budget (F.up v) (F.up_mono bot_le) (F.up_mono le_top)
  rwa [F.d_sub, F.rk_sub] at h

variable [Coherent R]

theorem penalty_reg {n : ℝ} (hn : 0 ≤ n) (Y : C.Cut) :
    Penalty C Y Y n 0 (C.degree.reg n Y) 0 := by
  refine ⟨hn, le_rfl, fun u => ?_⟩
  rw [zero_mul, zero_mul, add_zero, add_zero, add_comm]
  exact C.degree.le_reg_add hn Y u

private theorem simple (hb : BoundTilt C S p q) {X M n}
    (hp : S.Rational p) (hq : S.Rational q) (hpq : p ≤ q)
    (hlo : (tLeft C.gen).sub p ≤ X) (hhi : X ≤ (tLeft C.gen).sub q)
    (bud : Budget S p q M 0) (hn : 0 ≤ n) (Y) :
    (C.tensor S).d X - (C.tensor S).d ((tLeft C.gen).sub p) ≤
      ((n * dist X (cylGrade C S p q Y) + C.degree.reg n Y * (rk q - rk p) +
        C.rank * M : ℝ) : EReal) := by
  have e : rk (⊤ : C.Cut) = C.rank := Sb.rk_top _
  rw [← e]
  have h : Cap C S p q X (rk (⊤ : C.Cut)) := by
    refine ⟨hp, hq, hpq, hlo, hhi, rk_nonneg _, fun v _ _ => ?_⟩
    rw [mul_sub, ← Sb.rk_cyl_inf, ← Sb.rk_cyl_inf, AF.sub_top, top_inf_eq, top_inf_eq]
    exact sub_le_sub_right (rk_mono inf_le_right) _
  simpa only [zero_mul, add_zero] using (hb h (penalty_reg C hn Y)).1 bud

theorem tiltLaws_of_whole (hw : ∀ T, WholeBound C T) : TiltLaws C S p q := by
  have hb : BoundTilt C S p q := boundTilt_of_whole C S p q hw
  refine ⟨hb, simple C S p q hb, ?_⟩
  intro X M n hp hq hpq hlo hhi bud hn Y
  let f := (tBraid S.gen C.gen).hom
  have hf : f.Monic := IsoA.hom_monic _
  have hd (U) : (C.tensor S).d (f.push U) = (S.tensor C).d U := by
    unfold f
    rw [← Bundle.map_tBraid_hom]
    exact Bundle.d_push _ _ (Bundle.satMono_of_isIso _ _ (IsoA.hom_isIso _)) _
  have he (u) : f.push ((tRight C.gen).sub u) = (tLeft C.gen).sub u := by
    rw [← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]
  have hc : f.push (cylGrade' C S p q Y) = cylGrade C S p q Y := by
    rw [cylGrade', grCut, Mor.push_sup, hf.push_inf, he, he,
      ← Sb.top_tensor, Sb.braid_push_tensor, Sb.tensor_top]
    rfl
  have hi (U) : dist (f.push X) (f.push U) = dist X U := by
    refine le_antisymm (f.dist_push_le ..) ?_
    simpa only [hf.pull_push] using f.dist_pull_le (f.push X) (f.push U)
  rw [← hd, ← hd, he, ← hi, hc]
  exact simple C S p q hb hp hq hpq ((he _).ge.trans (f.push_mono hlo))
    ((f.push_mono hhi).trans (he _).le) bud hn Y

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Tilt
