module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Size.Slack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# Gap in sector and admitted chimes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {N P : ℕ}

namespace AdmitEstimates
open scoped BigOperators
open BS
variable [Fintype ι] (api : AdmitEstimates p)
include api

lemma single {Z : Reg R} {F : BS (B ⊗ᵣ A)} {f g : Shot A Z}
    (a : Admit p S F) (hf : f.Ok) (hg : g.Ok) (t : ℝ) :
    (f.see F).call (g.see F) t ≤
      𝔼 i, (f.view (S.x i)).call (g.view (S.x i)) t := by
  simpa only [roof_const] using api.compare f (fun _ : Unit => g) a hf (fun _ => hg) t

lemma dist_sq {Z : Reg R} {F : BS (B ⊗ᵣ A)} {f g : Shot A Z}
    (a : Admit p S F) (hf : f.Ok) (hg : g.Ok) :
    (f.see F).d (g.see F) ^ 2 ≤ 𝔼 i, (f.view (S.x i)).d (g.view (S.x i)) ^ 2 :=
  BS.d_sq_le_of_call (api.single a hf hg) (api.single a hg hf)

end AdmitEstimates

variable {rep : ι → Fin N → Fin N}

namespace Chime
open BS
variable (x : Chime R rel N)

@[simp] lemma root_b : x.root.b = x.probe := rfl
@[simp] lemma tip_b (j : Fin N) : (x.tip j).b = 0 := rfl

lemma tip_ok (j : Fin N) : (x.tip j).Ok := ⟨free_zero, simple_zero⟩

variable {x} (s : Size P rep)
include s

omit [NeutralTensor R] in
private lemma via {F G H : BS A} (a : F.d H ^ 2 ≤ (slack P ^ 2)^2)
    (b : H.d G ^ 2 = 1) :
    1 - slack P ≤ F.d G ∧ F.d G ≤ 1 + slack P := by
  have : F.d H ≤ slack P := (le_of_sq_le_sq a (by positivity)).trans s.slack_sq
  have : H.d G = 1 := by nlinarith [H.d_nonneg G]
  exact ⟨by linarith [H.triangle F G, F.d_comm H], by linarith [F.triangle H G]⟩

lemma Good.view_gap (g : x.Good P rep) (t : x.time = 1) (i : ι) (j : Fin N) :
    (x.root.view (x.cell.x i)).d ((x.tip j).view (x.cell.x i)) ≤ 1 + slack P := by
  have h := g.quiet i j
  rw [t, mul_one] at h
  refine (via s h ?_).2
  simp only [replay, tip, ending, Shot.view, d_mv, d_tensR, d_zero_sq]
  exact t

variable [Fintype ι] [Nonempty ι]

lemma Good.see_gap (api : AdmitEstimates p)
    (g : x.Good P rep) (t : x.time = 1)
    {F : BS (B ⊗ᵣ x.a)} (a : Admit p x.cell F) (j : Fin N) :
    1 - slack P ≤ (x.root.see F).d ((x.tip j).see F) ∧
      (x.root.see F).d ((x.tip j).see F) ≤ 1 + slack P := by
  apply via (H := (x.replay j).see F) s
  · have ok : (x.replay j).Ok := ⟨g.root.free, g.root.simple⟩
    apply (api.dist_sq a g.root ok).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro i _
    simpa only [t, mul_one] using g.quiet i j
  · simp only [replay, tip, ending, Shot.see, d_mv, d_tensR, d_zero_sq]
    exact t

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
