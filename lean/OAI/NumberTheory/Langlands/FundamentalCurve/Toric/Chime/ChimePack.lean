module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Size.Slack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Gap
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot.ShotZip

/-!
# Apply packing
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
variable {rep : ι → Fin N → Fin N}

namespace Chime
open Link BS
variable (x y : Chime R rel N)
variable {x} [Fintype ι] [Nonempty ι] (api : AdmitEstimates p)
include api

private lemma test {base : Chime R rel N} [NeZero N] (s : Size P rep)
    (g : x.Good P rep) (e : Word base x) (t : x.time = 1)
    {F : BS (A ⊗ᵣ x.a)} {v : ℝ}
    (a : Admit p x.cell F) (l : Support p x.cell F v) (b : F.sq ≤ ((P:ℝ)/4)^2 + 1)
    (k : Ceiling base p P rep v) :
    Test P (x.root.see F) (fun j => (x.tip j).see F) where
  center := by simp [Shot.see_mean, l.mean, g.mean]
  centers j := by simp [Shot.see_mean, l.mean]
  small := by
    apply le_of_sq_le_sq _ s.pos.le
    rw [d_zero_sq, Shot.see_sq, root_b, g.mean, ← time, t]
    nlinarith [s.largeR]
  smalls j := by
    apply le_of_sq_le_sq _ s.pos.le
    rw [d_zero_sq, Shot.see_sq, tip_b, mean_zero, sq_zero]
    nlinarith [s.largeR]
  lower j := s.gap_lower (g.see_gap s api t a j).1
  upper j := le_trans (s.gap_upper (d_nonneg ..) (g.see_gap s api t a j).2).le (by norm_num)
  heat := word_heat api s g e t a l k

lemma collision (pack : BS.Packing R) (s : Size P rep)
    (g : x.Good P rep) (t : x.time = 1) :
    ∃ (E : Reg R) (F : BS (E ⊗ᵣ x.a)) (j k : Fin N),
      Admit p x.cell F ∧ j ≠ k ∧
        ((x.tip j).see F).d ((x.tip k).see F) ^ 2 ≤ 1 / (P:ℝ)^8 := by
  have := s.ne_zero
  obtain ⟨δ,d,c⟩ := ceiling api s
  obtain ⟨_,f,y,g',w,t',_,_,a,l,b⟩ := frontier api g t d
  obtain ⟨j,k,n,r⟩ := pack P N (le_trans (by decide) s.large) s.count
    (test api s g' w t' a l b (c f))
  have e : ¬ Escape p x.cell (x.go j) (x.go k) (x.time / (P:ℝ)^8) := by
    intro h
    have z := s.pos
    have q := (w.escape api g h).2 (by rw [t']; positivity) a
    rw [t'] at q
    exact r.not_gt q
  rw [t, Escape] at e
  push Not at e
  obtain ⟨_,_,_,u,v⟩ := e
  exact ⟨_,_,j,k,u,n,v⟩

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
