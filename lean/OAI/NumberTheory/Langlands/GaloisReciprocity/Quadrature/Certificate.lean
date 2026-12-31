module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Projection
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.TablePay

/-!
# Comparing with the joint reading

An inequality derived separately on the two signs and averaged.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

variable {n : ℕ} {I : Type} [Fintype I]
open Real

/-- Continuous inequalities obtained from readings. -/
def Certificate (s : Probe I n) (p : Panel n) (W P : Slab n) : Prop :=
  s.Valid W P ∧
  (n:ℝ) ≤ loadSq p W ∧
  (s.q:ℝ) ≤ allowance p W P + √(loadSq p W - n) * √(p.R + s.t)

private theorem triangle {x y z S F q N B C : ℝ}
    (hx : x^2 ≤ S-N) (hy : y^2 ≤ B) (hz : z^2 = S+F-2*C)
    (dif : B = N+F-2*q) (pos : 0 ≤ z) (tri : z ≤ x+y) :
    0 ≤ S-N ∧ q ≤ C + √(S-N) * √B := by
  have pos' := (sq_nonneg _).trans hx
  refine ⟨pos',?_⟩
  have le : z^2 ≤ (√(S-N) + √B)^2 := by
    apply pow_le_pow_left₀ pos
    exact tri.trans (add_le_add (le_sqrt_of_sq_le hx) (le_sqrt_of_sq_le hy))
  rw [add_sq,sq_sqrt pos', sq_sqrt ((sq_nonneg _).trans hy)] at le
  linarith

private theorem mean {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (√A + √B)/2 ≤ √((A+B)/2) := by
  apply le_sqrt_of_sq_le
  linarith [sq_nonneg (√A - √B),sq_sqrt ha,sq_sqrt hb]


namespace Table
variable {g : Table n} {p : Panel n} {s : Probe I n} {W P : Slab n}

private theorem sign (valid : s.Valid W P) (fits : g.Fits p W P) {r}
    (read : g.Reading (g.D W r) s.q) :
    let S := g.S W r
    0 ≤ g.pair S S - n ∧
    (s.q:ℝ) ≤ g.pair S g.F + √(g.pair S S - n) * √(p.R + s.t) := by
  unfold Reading at read
  dsimp only at read
  unfold S
  obtain ⟨u,a,b,x,y,z,slot,common,superadd,hx,hy,hz,pos,tri⟩ := read
  have dif : p.R + s.t = n + g.pair g.F g.F - 2*s.q := by
    rw [ff fits valid.idem,valid.trace]
    have c : (s.t:ℝ) + s.q = n := by exact_mod_cast s.count
    linarith
  have large : (n:ℝ) ≤ a :=
    le_trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => slot j)) superadd
  exact triangle (x := x) (y := y) (by linarith) (by linarith) hz dif pos tri

theorem certificate (valid : s.Valid W P) (fits : g.Fits p W P)
    (read : g.Both W s.q) : Certificate s p W P := by
  let gap (r) := g.pair (g.S W r) (g.S W r) - n
  have avg : loadSq p W - n = (gap √2 + gap (-√2))/2 := by
    rw [← load fits]
    unfold gap
    ring

  obtain ⟨p0,p1⟩ := sign valid fits read.1
  obtain ⟨m0,m1⟩ := sign valid fits read.2
  refine ⟨valid,sub_nonneg.mp (avg.symm ▸ div_nonneg (add_nonneg p0 m0) (by norm_num)),?_⟩
  rw [avg]
  refine le_trans ?_ (add_le_add (budget fits)
    (mul_le_mul_of_nonneg_right (mean p0 m0) (sqrt_nonneg _)))
  linarith

end Table

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
