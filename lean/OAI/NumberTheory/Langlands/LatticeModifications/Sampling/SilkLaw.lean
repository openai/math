module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ShellLaw
import OAI.AlgebraicGeometry.Langlands.Stability.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Weave
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Germ
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Detection

/-!
# Proof of the shell law
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands

open Affinoid


open Silk Wall

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}

private lemma warm {S : Shell r K} {d : Vec r ℝ} {a : Vec r K} {q v}
    (P : Petal S d a) (h : S.Curve v) (s : S.Supports q d v) :
    Cap.Warm P.ω (q * P.m) (v ∘ P.path) where
  bound := by
    obtain ⟨B,b⟩ := h.bounded
    exact ⟨B,fun x hx => b _ (P.stay x hx).1⟩
  slope x hx t ht hi := by
    obtain ⟨has,e⟩ := P.stay x hx
    rw [mul_assoc]
    exact s _ has _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
      (fun i => by rw [e]; gcongr; exact hi i)
  curve x hx ha := by
    obtain ⟨y,t,e⟩ := P.flower x hx
    have := h.curve y t (fun z => by rw [← e]; exact (P.stay _ (hx z)).1) ha
    simp_rw [Function.comp_apply, e]
    exact this

private theorem law (st : Stability.ValueThm) : ShellLaw where
  supplies {G} F r hr ε hε := by
    obtain ⟨u,hu,b⟩ := Cap.budget r hr ε hε
    refine ⟨u+1, by simp [hu], fun S h U sub o n => ?_⟩
    have count : (Set.range (norm : F.K → ℝ)).Countable := by
      refine ((Set.countable_range (fun q : ℚ => pRad G.p q)).insert 0).mono ?_
      rintro _ ⟨x,rfl⟩
      by_cases z : x = 0
      · simp [z]
      obtain ⟨q,e⟩ := F.value z
      exact Or.inr ⟨q,e.symm⟩
    obtain ⟨W,hw,ow,nw,germ⟩ := opens G.p st count h U sub o n
    refine ⟨W,hw,ow,nw,fun d hd hv T t gap q hq => ?_⟩
    obtain ⟨a,⟨B⟩⟩ := germ d hd hv
    exact weave B Cap.detection hr t hε hu b hq gap fun k v e => warm _ e.1 e.2

theorem shellLaw : ShellLaw := law Stability.valueThm

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
