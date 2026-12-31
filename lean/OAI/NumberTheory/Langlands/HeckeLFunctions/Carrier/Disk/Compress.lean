module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Disk.Shift

/-! Small factorization cuts the infimum defining carrier cost. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Disk

open Analysis.Langlands

open FundamentalCurve Forms CategoryTheory
attribute [local instance low] InnerProductSpace.complexToReal

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Stand n H}
  {k : Type} [Field k] [Points k] [Points.HeightAPI k]
  {D E : Disk k S} {f : D.R ⟶ E.R}

theorem Moves.on_j (m : D.Moves E f) (d : D.Valid) (e : E.Valid)
    (a : D.Anchored) (t) :
    PSquare.map (D.send E f) (PSquare.map D.j t) = PSquare.map E.j t := by
  have h : D.send E f ∘L D.j = E.j :=
    ContinuousLinearMap.ext fun u => e.eq_j (m.shift.definite d e (d.definite a u))
  rw [← h, PSquare.map_comp, ContinuousLinearMap.comp_apply]

omit [Points.HeightAPI k] in
private theorem triangle (a b) :
    gamma D.a a ≤ gamma D.a b + gamma D.a (a - b) := by
  simpa using! (gamma D.a).add_le' b (a - b)

theorem Moves.compress (m : D.Moves E f) (d : D.Valid) (e : E.Valid)
    (a : D.Anchored) (t) {c}
    (fact : ∀ u : E.Rˣ, ∃ (F : Disk k S) (i : D.R ⟶ F.R) (j : F.R ⟶ E.R) (v : F.Rˣ),
      i ≫ j = f ∧ j v = u ∧
      F.Valid ∧ D.Moves F i ∧ F.Moves E j ∧ (F.Anchored → c ≤ F.cost t)) :
    c ≤ E.cost t := by
  let z := PSquare.map D.j t
  suffices h : ∀ w, c - ‖z - w‖ ≤ gamma E.a (PSquare.map (D.send E f) w) by
    simpa [z, cost_eq, m.on_j d e a] using h z
  intro w
  refine (intoSquare_dense D.Q).induction_on w (isClosed_le (by fun_prop)
    ((continuous_gamma _ e.many).comp (PSquare.map (D.send E f)).continuous)) ?_
  intro x
  obtain ⟨p, hp⟩ := Phi.exists_squareLift d.many.isFlatRing x
  rw [m.shift.square d e]
  apply ((gamma_spec E.a e.many).ordinary _).2
  rintro _ ⟨b, hb, rfl⟩
  -- A single unit accounts for the difference of lifts.
  obtain ⟨l, pos, u, hu⟩ := hb.sub_mem (Phi.SquareLift.map hp f) e.many.isFlatRing
  obtain ⟨F, i, j, v, hf, hv, g, I, J, h⟩ := fact u
  let p' := Trop.map i.hom p + (l : ℚ)⁻¹ • Trop.prin k v
  have hp' : Phi.SquareLift (Square.map (Phi.map i) x) p' := by
    rw [← add_zero (Square.map _ x)]
    exact (Phi.SquareLift.map hp i).add (.principal
      ((Trop.principals k _).smul_mem _ (Trop.prin_mem_principals k v)))
  have eq : Trop.map j.hom p' = b := by
    rw [← Nat.cast_smul_eq_nsmul ℚ] at hu
    have h1 : j.hom.comp i.hom = f.hom := congrArg CommAlgCat.Hom.hom hf
    have h2 : Units.map j.hom.toMonoidHom v = u := Units.ext hv
    unfold p'
    rw [map_add, ← Trop.map_comp, h1, map_smul, Trop.map_prin, h2, ← hu,
      inv_smul_smul₀ (by positivity), add_sub_cancel]
  have eq' : E.a |b| = F.a |p'| := by
    rw [← eq, ← Trop.map_abs, e.price, g.price]
    exact Finset.sum_congr rfl fun _ _ => J.fee ..
  rw [eq', sub_le_iff_le_add]
  refine (h (I.shift.anchored d g a)).trans ?_
  rw [cost_eq, ← I.on_j d g a]
  refine (triangle _ (PSquare.map (D.send F i) (intoSquare D.Q x))).trans
    (add_le_add ?_ ?_)
  · rw [I.shift.square d g]
    exact ((gamma_spec F.a g.many).ordinary _).1 ⟨p', hp', rfl⟩
  · rw [← map_sub]
    exact (I.shift.decreases d g _).trans
      ((one_mul _).trans_le ((gamma_spec D.a d.many).norm _))

theorem Valid.cost_bound (d : D.Valid) {x p} (h : Phi.SquareLift x p) (t) :
    D.cost t ≤ D.a |p| + ‖PSquare.map D.j t - intoSquare D.Q x‖ :=
  (triangle _ (intoSquare D.Q x)).trans (add_le_add
    (((gamma_spec D.a d.many).ordinary _).1 ⟨p, h, rfl⟩)
    ((gamma_spec D.a d.many).norm _))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Disk
