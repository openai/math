module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Disk.Trace

/-! Maps between carriers, allowing motions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

namespace Disk

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Stand n H}
  {k : Type} [Field k] [Points k]

variable (D E : Disk k S)

abbrev send (f : D.R ⟶ E.R) : D.V →L[ℝ] E.V :=
  D.Q.map E.Q (Phi.map f)

/-- Moves preserving prices and stable vectors. -/
structure Moves (f : D.R ⟶ E.R) : Prop where
  fee (i d) : E.fee i (Trop.map f.hom d) = D.fee i d
  vec (i p) : E.v i (Phi.map f p) = D.v i p

/-- Comparison allowing motion. -/
structure Shift (F : Legs n H →L[ℝ] Legs n H) (r : Fin n → ℝ) (B : ℝ)
    (f : D.R ⟶ E.R) : Prop where
  onto : Function.Surjective F
  norm (i u) : ‖F u i‖ ^ 2 = r i * ‖u i‖ ^ 2
  pos : 0 < B
  max (i) : r i ≤ B
  fee (i d) : E.fee i (Trop.map f.hom d) = r i * D.fee i d
  test (i p u) :
    ⟪E.v i (Phi.map f p), S.I i (F u i)⟫ = r i * ⟪D.v i p, S.I i (u i)⟫

variable {D E} {F : Legs n H →L[ℝ] Legs n H} {r : Fin n → ℝ} {B : ℝ} {f : D.R ⟶ E.R}

theorem Moves.shift (h : D.Moves E f) :
    D.Shift E (ContinuousLinearMap.id ..) (fun _ => 1) 1 f :=
  ⟨Function.surjective_id, by simp, one_pos, fun _ => le_rfl, by simp [h.fee], by simp [h.vec]⟩

variable [Points.HeightAPI k]

namespace Shift

open Analysis.Langlands

variable (h : D.Shift E F r B f) (d : D.Valid) (e : E.Valid)
include h d e

theorem q (i p) : (E.fee i).q (Phi.map f p) = r i * (D.fee i).q p := by
  obtain ⟨x,hx⟩ := Phi.exists_lift d.many.isFlatRing p
  rw [Trop.Price.q_lift _ d.many hx, Trop.Price.q_lift _ e.many (hx.map f), h.fee]

theorem of (p) : D.send E f (D.Q.of p) = E.Q.of (Phi.map f p) := by
  refine D.Q.map_of E.Q (C := Real.sqrt B) ?_ p
  intro x
  rw [RatPSD.norm, RatPSD.norm, ← Real.sqrt_mul h.pos.le]
  apply Real.sqrt_le_sqrt
  rw [← e.sum_q, ← d.sum_q, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (h.q d e i _).trans_le (mul_le_mul_of_nonneg_right (h.max i) ((D.fee i).q.nonneg _))

theorem slice (i p) :
    ‖E.slice i (D.send E f p)‖ ^ 2 = r i * ‖D.slice i p‖ ^ 2 := by
  refine D.Q.denseRange_of.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [h.of d e, e.slice_of, d.slice_of, RatPSD.norm_of_sq, RatPSD.norm_of_sq, h.q d e]

theorem pair (i p u) :
    ⟪E.project (D.send E f p) i, S.I i (F u i)⟫ = r i * ⟪D.project p i, S.I i (u i)⟫ := by
  refine D.Q.denseRange_of.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [h.of d e, e.project_of, d.project_of]
  exact h.test i x u

theorem definite {u p} (hp : D.Definite u p) :
    E.Definite (F u) (D.send E f p) := by
  have s (i) : ‖E.slice i (D.send E f p)‖ ^ 2 = ‖F u i‖ ^ 2 := by
    rw [h.slice d e, d.slice_definite i hp, h.norm]
  constructor
  · ext i
    change E.project (D.send E f p) i = S.I i (F u i)
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real, h.pair d e, hp.vec, LinearIsometry.norm_map,
      show S.put u i = S.I i (u i) from rfl, real_inner_self_eq_norm_sq,
      LinearIsometry.norm_map, ← h.norm, ← s]
    linarith [e.slice_bound i (D.send E f p)]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← e.slice_sum, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => s i

theorem anchored (a : D.Anchored) : E.Anchored := by
  intro v
  obtain ⟨u,rfl⟩ := h.onto v
  exact ⟨_, h.definite d e (d.definite a u)⟩

theorem square (x) :
    PSquare.map (D.send E f) (intoSquare D.Q x) =
      intoSquare E.Q (Square.map (Phi.map f) x) := by
  induction x using Square.induction_on with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | mul x y =>
    rw [intoSquare_mul, PSquare.map_mul, Square.map_mul, intoSquare_mul, h.of d e, h.of d e]

theorem decreases (z) :
    gamma E.a (PSquare.map (D.send E f) z) ≤ B * gamma D.a z := by
  refine (intoSquare_dense D.Q).induction_on z (isClosed_le
    ((continuous_gamma E.a e.many).comp (PSquare.map (D.send E f)).continuous)
    (continuous_const.mul (continuous_gamma D.a d.many))) ?_
  intro x
  rw [h.square d e, ← div_le_iff₀' h.pos]
  apply ((gamma_spec D.a d.many).ordinary x).2
  rintro _ ⟨y,hy,rfl⟩
  rw [div_le_iff₀' h.pos]
  refine le_trans (((gamma_spec E.a e.many).ordinary _).1
    ⟨_, Phi.SquareLift.map hy f, rfl⟩) ?_
  rw [← Trop.map_abs, d.price, e.price, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (h.fee i _).trans_le (mul_le_mul_of_nonneg_right (h.max i)
      ((D.fee i).nonneg' (abs_nonneg y)))

theorem cost (a : D.Anchored) (t) :
    E.cost (PSquare.map F t) ≤ B * D.cost t := by
  have eq : D.send E f ∘L D.j = E.j ∘L F :=
    ContinuousLinearMap.ext fun u => e.eq_j (h.definite d e (d.definite a u))
  rw [cost_eq, ← ContinuousLinearMap.comp_apply, ← PSquare.map_comp, ← eq, PSquare.map_comp]
  exact h.decreases d e _

end Shift

theorem Moves.cost (h : D.Moves E f) (d : D.Valid) (e : E.Valid) (a : D.Anchored) (t) :
    E.cost t ≤ D.cost t := by
  simpa using h.shift.cost d e a t

end Disk
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
