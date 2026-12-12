module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SingularLayer

/-!
# Kernel property of the diagonal

Given that `z` (combination of scalar multiplications) satisfies a
low-degree property, we show that in degree `2m+1` the image of diagonal
pullback lies in the kernel of any diamond-invariant operator.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup AlgebraicGeometry CategoryTheory FreeAbelianGroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel Betti Cell

variable {M : ℕ} (X : Model M) (m : ℕ) (γ : Gamma0 M) (z : FreeAbelianGroup ℤ)

/-- The low-degree property. -/
def Low : Prop :=
  ∀ (i : ℤ), i ≤ m → ∀ x : Hs (X.kuga m) i,
    sp (X.kDiamond γ m) (zp (scale X m z) x) = zp (scale X m z) x

theorem plain_scale {i : ℤ} (x : Hs (X.kuga m) i) :
    plain (zp (scale X m z) x) =
      lift (fun a => pullH ℂ ((X.kScale (fun _ => a)).an Qc) i (plain x)) z := by
  induction z using FreeAbelianGroup.induction_on with
  | of => simp [scale_of, zp_of, plain_sp]
  | _ => simp [*]

theorem low_of_plain (h :
    ∀ (i : ℤ), i ≤ m → ∀ x : cohom ℂ ((X.kuga m).pt Qc) i,
      let y := lift (fun a => pullH ℂ ((X.kScale (fun _ => a)).an Qc) i x) z
      pullH ℂ ((X.kDiamond γ m).an Qc) i y = y) :
    Low X m γ z := by
  intro i hi x
  apply plain.injective
  rw [plain_sp, plain_scale]
  exact h i hi _

/-- `m+1`, dimension of Kuga K. -/
def mid (m : ℕ) : ℤ := m+1

/-- Twice `mid`, degree of the regulator construction. -/
def top (m : ℕ) : ℤ := mid m + mid m

/-- One lower, for the trace. -/
def pen (m : ℕ) : ℤ := 1 + (m : ℤ) * 2

theorem pen_succ (m : ℕ) : pen m + 1 = top m := by
  unfold pen top mid; omega

/-- The diagonal arrow as a cell map. -/
def diagMap : S (X.kuga m) ⟶ S (square X m) :=
  singleZ (diagonal X m γ z)

theorem pull_diagMap_prod {i j k : ℤ} (e : i+j=k)
    (x : Hs (X.kuga m) i) (y : Hs (X.kuga m) j) :
    hPull (diagMap X m γ z) (prod e x y) =
      cup e (zp (scale X m z) x - sp (X.kDiamond γ m) (zp (scale X m z) x))
        (zp (scale X m z) y) := by
  rw [diagMap, ← zp_eq, diagonal, zp_prod, diffScale,
    map_sub, LinearMap.sub_apply, zp_comp, zp_of]

variable {X m γ z}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Low.kill (low : Low X m γ z) (gen : Generated)
    (π : Hs (X.kuga m) (pen m) →ₗ[ℂ] V)
    (inv : ∀ x, π (sp (X.kDiamond γ m) x) = π x)
    (w) : π (hPull (diagMap X m γ z) w) = 0 := by
  apply gen.prod_ind _ _ _ w
  · rw [map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, add_zero]
  · intro i j e x y
    rw [pull_diagMap_prod]
    by_cases h : i ≤ m
    · rw [low _ h, sub_self, map_zero, LinearMap.zero_apply, map_zero]
    · have hy := low j (by unfold pen at e; omega) y
      rw [map_sub, LinearMap.sub_apply, map_sub, ← inv, sp_cup, hy, sub_self]

theorem Low.kill_delta (low : Low X m γ z) (gen : Generated)
    (π : Hs (X.kuga m) (pen m) →ₗ[ℂ] V)
    (inv : ∀ x, π (sp (X.kDiamond γ m) x) = π x)
    (x) (hx : delta (diagMap X m γ z) (pen_succ m) x = 0) :
    π x = 0 := by
  obtain ⟨w, rfl⟩ := (exact_pullS_δS _ _ _ _ x).mp hx
  exact low.kill gen π inv w

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
