module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj

/-! # Gauge representations on generated systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Groups.RSys.Pred

variable {K : IntermediateField ℚ ℂ} {I : Type*} {p : Pred K I}
variable {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}

lemma Generate.gen_eq (hx : p.Generate X) {i j : Gen K I}
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃Y : RSys K I a⦄, p Y → Y.gen i = Y.gen j) :
    X.gen i = X.gen j := by
  induction hx with
  | of h' => exact h h'
  | unit => simp
  | sum _ _ hx hy => rw [sum_gen, sum_gen, hx, hy]
  | tens _ _ hx hy => rw [tens_gen, tens_gen, hx, hy]
  | dual _ hx => rw [dual_gen, dual_gen, hx]
  | @subquotient _ _ _ _ _ _ A B _ hs hy =>
    suffices A.genElt i = A.genElt j from congrArg Subtype.val this
    rw [← hs.generatedBy.proj_genElt, ← hs.generatedBy.proj_genElt]
    congr 1
    exact Subtype.ext hy


lemma Generate.gen_mul (hx : p.Generate X) {i j k : Gen K I}
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃Y : RSys K I a⦄,
      p Y → Y.gen k = Y.gen i * Y.gen j) :
    X.gen k = X.gen i * X.gen j := by
  induction hx with
  | of h' => exact h h'
  | unit => simp
  | sum _ _ hx hy => rw [sum_gen, sum_gen, sum_gen, hx, hy, ← map_mul]; rfl
  | tens _ _ hx hy => rw [tens_gen, tens_gen, tens_gen, hx, hy, ← map_mul]; rfl
  | dual _ hx => rw [dual_gen, dual_gen, dual_gen, hx, map_mul]
  | @subquotient _ _ _ _ _ _ A B _ hs hy =>
    suffices A.genElt k = A.genElt i * A.genElt j from congrArg Subtype.val this
    rw [← hs.generatedBy.proj_genElt, ← hs.generatedBy.proj_genElt,
      ← hs.generatedBy.proj_genElt, ← map_mul]
    congr 1
    exact Subtype.ext hy

end Groups.RSys.Pred

variable {K : Type} [Field K] {s : K →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n] {X : GSys s n}

lemma IsNori.T_mul (hx : IsNori s X) (g h : Gauge s) :
    X.T (g*h) = X.T g * X.T h := by
  refine hx.gen_mul (i := .inl g) (j := .inl h) (k := .inl (g*h)) ?_
  rintro _ _ _ _ ⟨_,_,_,rfl⟩
  exact Gauge.mul_gl ..


lemma IsNori.T_one (hx : IsNori s X) : X.T 1 = 1 :=
  mul_right_cancel (b := X.T 1) (by rw [← hx.T_mul, one_mul, one_mul])

lemma IsNori.T_inv (hx : IsNori s X) (g : Gauge s) : X.T g⁻¹ = (X.T g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hx.T_mul, inv_mul_cancel, hx.T_one])

end OAI.NumberTheory.Transcendence
