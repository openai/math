module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.SourceFields

/-!
# The two source models

Interface giving both (a) models from the classification and (b) realizations
of any specified source by an abstract curve function field.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

/-- A realization of source coordinates in the function field. -/
public structure Model (O : Place F) (g : ℕ) (a b : K) where
  source : Source g a b
  genus_eq : genus F = g
  x : F
  y : F
  leading (j : ℕ) : Valid g j → Leading O j (term g j x y)
  reg_x {P} : P ≠ O → P.Reg x
  reg_y {P} : P ≠ O → P.Reg y
  eqn {P} : P ≠ O →
    (if g = 0 then P.res y = 0 else (P.res y)^2 = (P.res x)^3 + a*P.res x + b)
  lift {u v} : (if g = 0 then v = 0 else v^2 = u^3 + a*u + b) →
    ∃ P, P ≠ O ∧ P.res x = u ∧ P.res y = v
  inj {P Q} : P ≠ O → Q ≠ O → P.res x = Q.res x → P.res y = Q.res y → P = Q

variable {O : Place F} {g : ℕ} {a b : K}

section
variable [RiemannRochBounds] [IsCurve F]

private def line (a b : K) {x : F} (h : Leading O 1 x) : Model O 0 a b where
  source := .inl rfl
  genus_eq := h.genus_zero
  x := x
  y := 0
  leading n _ := by simpa [term] using h.pow n
  reg_x := h.reg
  reg_y _ := Place.reg_zero _
  eqn _ := by simp
  lift {u v} e := by
    obtain ⟨P, p, hp⟩ := h.exists_res (by decide) u
    have := (ite_eq_left rfl).mp e
    exact ⟨P, p, hp, by simp [this]⟩
  inj p q e _ := h.injective_one p q e

/-- Model from a cubic chart. -/
@[expose] public def CubicChart.model (s : CubicChart O) : Model O 1 s.a s.b where
  source := .inr ⟨rfl, s.smooth⟩
  genus_eq := s.genus_one
  x := s.x
  y := s.y
  leading _ h := s.leading_term (h.resolve_left (by decide))
  reg_x := s.leading_x.reg
  reg_y := s.leading_y.reg
  eqn p := ite_eq_right (by decide : (1:ℕ) ≠ 0) |>.mpr (s.res_equation p)
  lift h := s.exists_res _ _ ((ite_eq_right (by decide : (1:ℕ) ≠ 0)).mp h)
  inj := s.res_injective

public theorem exists_model (h : g ≤ 1) (hg : genus F = g) (O : Place F) :
    ∃ a b, Nonempty (Model O g a b) := by
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · obtain ⟨x, hx⟩ := exists_line hg O
    exact ⟨0, 0, ⟨line _ _ hx⟩⟩
  · obtain ⟨s⟩ := exists_chart hg O
    exact ⟨_, _, ⟨s.model⟩⟩

public theorem Model.valid_of_leading (M : Model O g a b) {n : ℕ} {z : F}
    (h : Leading O n z) : Valid g n := by
  by_cases e : n = 1
  · subst n
    exact .inl (M.genus_eq.symm.trans h.genus_zero)
  · exact .inr e

open Polynomial in
private lemma cubic_poles {x y : F} (eq : y^2 = x^3 + C a * x + C b) (P : Place F) :
    2 * poles y P = 3 * poles x P := by
  let p := X^3 + Polynomial.C a * X + Polynomial.C b
  have eq' : y^2 = aeval x p := by simpa [p] using eq
  have deg : p.natDegree = 3 := by
    unfold p
    compute_degree!
  have h := congrArg (fun z => poles z P) eq'
  rw [poles_pow, poles_aeval, deg] at h
  simpa using h

private lemma cubic_model {x y : F}
    (sm : 4*a^3 + 27*b^2 ≠ 0) (eq : y^2 = x^3 + C a * x + C b)
    (hx : Nonconstant x) (deg : fdeg x ≤ 2) :
    ∃ O : Place F, Nonempty (Model O 1 a b) := by
  obtain ⟨O, o⟩ := hx.exists_pole
  have low : O.ord x ≤ -2 := by
    have h := cubic_poles eq O
    rw [poles_apply_of_neg o] at h
    omega
  have px := (Leading.of_degree (n := 2) low deg (by decide)).poles_eq
  have py : poles y = Finsupp.single O 3 := by
    classical
    refine Finsupp.ext fun P => ?_
    have h := cubic_poles eq P
    rw [px, Finsupp.single_apply] at h
    rw [Finsupp.single_apply]
    split_ifs at h ⊢ <;> omega
  let s : CubicChart O := ⟨a, b, sm, x, y, eq, px, py⟩
  exact ⟨O, ⟨s.model⟩⟩

end

open scoped IntermediateField in
private lemma isCurve {x : F} (hx : Nonconstant x) (h : 1 ≤ Module.finrank K⟮x⟯ F) :
    IsCurve F :=
  ⟨x, hx, Module.finite_of_finrank_pos h⟩

public theorem Source.realize [RiemannRochBounds] (h : Source g a b) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : IsCurve F)
      (O : Place F), Nonempty (Model O g a b) := by
  rcases h with rfl | ⟨rfl, sm⟩
  · obtain ⟨F, _, _, x, hx, hr⟩ := exists_line_field K
    change Nonconstant x at hx
    have := isCurve hx hr.ge
    obtain ⟨O, o⟩ := hx.exists_pole
    have lead : Leading O 1 x := .of_degree (by omega) (hx.fdeg_eq.trans hr).le (by decide)
    exact ⟨F, _, _, this, O, ⟨line a b lead⟩⟩
  · obtain ⟨F, _, _, x, y, hx, eq, lo, hi⟩ := exists_cubic_field a b
    change Nonconstant x at hx
    have := isCurve hx lo
    exact ⟨F, _, _, this, cubic_model sm eq hx (hx.fdeg_eq.trans_le hi)⟩

namespace Model

open scoped Classical

variable (M : Model O g a b)

/-- The point code corresponding to a place. -/
@[expose] public def point (P : Place F) : Fin 3 → K :=
  if P = O then 0 else ![1, P.res M.x, P.res M.y]

public lemma on_iff (q : Fin 3 → K) :
    On g a b q ↔ ∃ P, M.point P = q := by
  constructor
  · rintro (rfl | ⟨q0, eq⟩)
    · exact ⟨O, by simp [point]⟩
    obtain ⟨P, p, x, y⟩ := M.lift eq
    refine ⟨P, ?_⟩
    rw [point, ite_eq_right p]
    funext i
    fin_cases i
    · exact q0.symm
    · exact x
    · exact y
  · rintro ⟨P, rfl⟩
    unfold point
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, M.eqn (by assumption)⟩

public lemma point_inj : Function.Injective M.point := by
  intro P Q e
  unfold point at e
  split_ifs at e with p q q
  · exact p.trans q.symm
  · exact (zero_ne_one (α := K) (congrFun e 0)).elim
  · exact (zero_ne_one (α := K) (congrFun e.symm 0)).elim
  · exact M.inj p q (congrFun e 1) (congrFun e 2)

end Model
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
