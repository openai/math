module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Comparison

/-!
# Deligne formula by specializing a frame

We can go back from a polynomial comparison frame to the Deligne
description. This makes identification on morphisms explicit.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open LieTheory.Langlands

open Module WeilDegree Polynomial Filter Topology

variable {k : Type} [Field k]

private theorem has_equiv {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (b : Basis m k V) (c : Basis n k W) (A : Matrix n m k) (h : MatInv A) :
    ∃ e : V ≃ₗ[k] W, mat k b c e.toLinearMap = A := by
  obtain ⟨f, hf⟩ := exists_mat (b := b) (c := c) A (fun _ _ => ⟨_, rfl⟩)
  obtain ⟨g, hg⟩ := exists_mat (b := c) (c := b) h.inv (fun _ _ => ⟨_, rfl⟩)
  have h₁ : g ∘ₗ f = LinearMap.id := by
    apply mat_injective (R := k) (b := b) (c := b)
    rw [mat_comp c, hf, hg, mat_id, h.inv_mul]
  have h₂ : f ∘ₗ g = LinearMap.id := by
    apply mat_injective (R := k) (b := c) (c := c)
    rw [mat_comp b, hf, hg, mat_id, h.mul_inv]
  exact ⟨LinearEquiv.ofLinearMap f g h₂ h₁, hf⟩

variable [CharZero k]

private theorem determined {m n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix m n k[X]) (B C : Matrix n n k[X]) (h : MatInv B)
    (dA : A.map derivative' = A * C) (dB : B.map derivative' = B * C)
    (z : B.map (aeval (0 : k)) = 1) (a : k) :
    A.map (aeval a) = A.map (aeval (0 : k)) * B.map (aeval a) := by
  let T := A * h.inv
  have e : T * B = A := by rw [show T = A * h.inv from rfl, Matrix.mul_assoc, h.inv_mul, Matrix.mul_one]
  have d : T.map derivative' = 0 := by
    rw [← e, deriv_mul, dB, ← Matrix.mul_assoc, add_eq_right] at dA
    exact h.cancel_right (dA.trans (Matrix.zero_mul _).symm)
  have c : T.map (aeval a) = T.map (aeval (0 : k)) := by
    ext i j
    have p : derivative (T i j) = 0 := Matrix.ext_iff.mpr d i j
    rw [Matrix.map_apply, Matrix.map_apply, eq_C_of_derivative_eq_zero p, aeval_C, aeval_C]
  rw [← e]
  simp only [Matrix.map_mul, z, Matrix.mul_one, c]

variable {W G : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [Group G]
  {c : W → k} {hc : IsParameter c} {i : W →* G}
  {V V' : FRep k G} {D D' : WD k W}
  (F : (comparison hc i).Frame V D)
  (F' : (comparison hc i).Frame V' D')

/-- Linear identification by specializing the frame at `a`. -/
def atPoint (a : k) : D ≃ₗ[k] V :=
  (has_equiv F.c F.b _ (F.inv.map (aeval a))).choose

theorem mat_atPoint (a : k) :
    mat k F.c F.b (atPoint F a).toLinearMap = F.Y.map (aeval a) :=
  (has_equiv F.c F.b _ (F.inv.map (aeval a))).choose_spec

theorem atPoint_from_zero (a : k) (x : D) :
    atPoint F a x = atPoint F 0 (endExp (a • D.N) x) := by
  suffices (atPoint F a).toLinearMap =
      (atPoint F 0).toLinearMap ∘ₗ endExp (a • D.N) from DFunLike.congr_fun this x
  apply mat_injective (R := k) (b := F.c) (c := F.b)
  rw [mat_comp F.c, mat_atPoint, mat_atPoint, ← Y_eval F.c D.nilpotent]
  apply determined _ _ _ (Y_inv F.c D.nilpotent) F.mono (Y_deriv F.c D.nilpotent)
  rw [Y_eval F.c D.nilpotent, zero_smul, endExp_zero]
  exact mat_id _

theorem atPoint_add (a b : k) (x : D) :
    atPoint F (a+b) x = atPoint F a (endExp (b • D.N) x) := by
  rw [atPoint_from_zero, atPoint_from_zero F a, exp_smul_add D.nilpotent]

/-- The Deligne formula, with shift in cocycle corresponding to evaluation point. -/
theorem formula (a : k) (w : W) (x : D) :
    V.ρ (i w) (atPoint F a x) =
    atPoint F a (endExp ((c w + normChar W k w * a - a) • D.N) (D.r.ρ w x)) := by
  let y := c w + normChar W k w * a
  have e : (aeval y).comp (action c w) = aeval a := by
    rw [aeval_action, show y - c w = normChar W k w * a from add_sub_cancel_left ..,
      inv_mul_cancel_left₀]
    exact zpow_ne_zero _ (cast_q_ne_zero W)
  have d : mat k[X] F.b F.b (V.ρ (i w)) * F.Y.map (action c w) =
      F.Y * mat k[X] F.c F.c (D.r.ρ w) := F.weil w
  rw [← atPoint_add, add_sub_cancel]
  suffices V.ρ (i w) ∘ₗ (atPoint F a).toLinearMap =
      (atPoint F y).toLinearMap ∘ₗ D.r.ρ w from DFunLike.congr_fun this x
  apply mat_injective (R := k) (b := F.c) (c := F.b)
  rw [mat_comp F.b, mat_comp F.c, mat_atPoint, mat_atPoint]
  have m := congrArg (fun z => z.map (aeval y)) d
  simp only [Matrix.map_mul, map_mat] at m
  rw [← e]
  exact m

theorem natural (f : V.Hom V') (a : k) (x : D) :
    atPoint F' a (F.map F' f x) = f (atPoint F a x) := by
  let u := F.map F' f
  let m := u.r.toLinearMap
  have z : (atPoint F' 0).toLinearMap ∘ₗ m = f.toLinearMap ∘ₗ (atPoint F 0).toLinearMap := by
    apply mat_injective (R := k) (b := F.c) (c := F'.b)
    rw [mat_comp F'.c, mat_comp F.b, mat_atPoint, mat_atPoint]
    exact F.natural F'.toWeilFrame f
  have hm : ∀ y, m (D.N y) = (1:k) • D'.N (m y) := fun y =>
    (u.map_N y).trans (one_smul k _).symm
  have e := commute_exp_smul D.nilpotent D'.nilpotent m 1 hm a x
  rw [mul_one] at e
  change atPoint F' a (m x) = _
  rw [atPoint_from_zero, atPoint_from_zero F, ← e]
  exact DFunLike.congr_fun z _

/-- Uniqueness test for monodromy (shift term irrelevant on inertia). -/
theorem IsParameter.mono_unique (hc : IsParameter c) {V : Type} [AddCommGroup V] [Module k V]
    {M N : End k V} (hM : IsNilpotent M) (hN : IsNilpotent N)
    (h : ∀ᶠ w in 𝓝 (1 : W), endExp (c w • M) = endExp (c w • N)) :
    M = N := by
  obtain ⟨w,d,t⟩ := (hc.frequently.and_eventually h).exists
  exact smul_right_injective _ d (endExp_inj (hM.smul _) (hN.smul _) t)

end OAI.NumberTheory.Langlands.LocalWD.Away
