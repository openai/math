module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial.Fusion

/-! Multiplication action on cells at machine degrees (zero outside possible degrees). -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial

open scoped Ac
set_option autoImplicit false

open PIT Supply Dust Pendulum

variable {I : Type} {M : Machine I} {i : I} {t : Tick M i} {ℓ : Lamp (M.bench i)} (G : t.Good ℓ)

include G in
public theorem index {h : Grade} (D : Tokens) (s : D ⊆ t.K) (d : deg D = h) :
    (M.R i).v h = t.w.v (t.cell D) := by
  subst h; exact G.agrees.obj s

public def dose (h : Grade) (X Y : Cell Badge) :
    Mor ((M.R i).v h ⊗ₒ t.w.v X) (t.w.v Y) := by
  classical
  exact if e : IsDeg t.K h then
    castArrow (congrArg (· ⊗ₒ t.w.v X)
      (index G _ e.choose_spec.1 e.choose_spec.2).symm) rfl
      (t.w.mult (t.cell e.choose) X Y)
    else 0

private theorem dose_eq {h : Grade} (D : Tokens) (s : D ⊆ t.K) (d : deg D = h)
    (X Y : Cell Badge) :
    ArrowEq (dose G h X Y) (t.w.mult (t.cell D) X Y) := by
  have e : IsDeg t.K h := ⟨D, s, d⟩
  rw [dose, dite_eq_left e]
  apply (castArrow_arrowEq ..).trans
  rw [deg_injective (e.choose_spec.2.trans d.symm)]
  exact .rfl

section Generic

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' U R R' : N}

private theorem replace (e : R = R')
    {a : Mor (R ⊗ₒ X) Y} {b : Mor (R ⊗ₒ X') Y'}
    {a' : Mor (R' ⊗ₒ X) Y} {b' : Mor (R' ⊗ₒ X') Y'}
    {p : Mor (X ⊗ₒ U) X'} {q : Mor (Y ⊗ₒ U) Y'}
    (ea : ArrowEq a a') (eb : ArrowEq b b')
    (h : a' ▷ₐ U ≫ₐ q = (tAssoc ..).hom ≫ₐ R' ◁ₐ p ≫ₐ b') :
    a ▷ₐ U ≫ₐ q = (tAssoc ..).hom ≫ₐ R ◁ₐ p ≫ₐ b := by
  subst R; rw [ea.eq, eb.eq, h]

private theorem wr_zero (X Y Z : N) : (0 : Mor X Y) ▷ₐ Z = 0 := by
  have e := add_tMap (0 : Mor X Y) 0 (aid Z)
  simpa using e

private theorem absent (x : X = X') (y : Y = Y') (z : IsZeroA R)
    (a : Mor (R ⊗ₒ X) Y) : ArrowEq a (0 : Mor (R ⊗ₒ X') Y') := by
  cases x; cases y
  apply ArrowEq.ofEq
  rw [← Mor.aid_seq a, ← tMap_aid, z, wr_zero, Mor.zero_seq]

end Generic

public theorem dose_join (h : Grade) {X X' Y Y' U : Cell Badge}
    (p : Join X U X') (q : Join Y U Y') (fit : Y'.Fits t.B)
    (next : ∀ D, deg D = h →
      Join X (t.cell D) Y ∧ Join X' (t.cell D) Y') :
    dose G h X Y ▷ₐ t.w.v U ≫ₐ t.w.mult Y U Y' =
      (tAssoc ..).hom ≫ₐ (M.R i).v h ◁ₐ t.w.mult X U X' ≫ₐ dose G h X' Y' := by
  by_cases e : IsDeg t.K h
  · obtain ⟨D, s, d⟩ := e
    obtain ⟨a, b⟩ := next D d
    exact replace (index G D s d) (dose_eq G D s d ..) (dose_eq G D s d ..)
      (fusion G.valid (turn a) q p (turn b) fit)
  · simp only [dose, dite_eq_right e, wr_zero, Mor.zero_seq, Mor.seq_zero]

public theorem dose_mul {h g k : Grade} (r : h + g = k)
    {P Q : Tokens} (p : P ⊆ t.K) (q : Q ⊆ t.K)
    (u : deg P = g) (v : deg Q = k) :
    ArrowEq ((M.R i).mul r) (dose G h (t.cell P) (t.cell Q)) := by
  by_cases e : IsDeg t.K h
  · obtain ⟨D, s, d⟩ := e
    apply ArrowEq.trans _ (dose_eq G D s d ..).symm
    subst g k h
    have E := G.agrees.mul (deg_cat r) q
    simp only [Graded.book, dite_eq_left r] at E
    exact E
  · rw [dose, dite_eq_right e]
    exact absent (index G P p u) (index G Q q v) (G.support h e) _

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial
