module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison
public import OAI.NumberTheory.Langlands.LocalWD.Away.Realizes
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Comparison away from the coefficient prime
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open LieTheory.Langlands

open Module WeilDegree Filter Topology

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Polynomial

/-- The Weil action on the polynomial ring. -/
def action (c : W → k) (w : W) : k[X] →ₐ[k] k[X] :=
  aeval (C ((normChar W k w)⁻¹) * (X - C (c w)))

theorem aeval_action (c : W → k) (w : W) (x : k) :
    (aeval x).comp (action c w) = aeval ((normChar W k w)⁻¹ * (x - c w)) := by
  apply algHom_ext
  simp only [action, AlgHom.comp_apply, aeval_X, _root_.map_mul, _root_.map_sub, aeval_C,
    Algebra.algebraMap_self_apply]

variable {c : W → k}

theorem IsParameter.const (hc : IsParameter c) (p : k[X])
    (hp : ∀ᶠ w in 𝓝 (1 : W), action c w p = p) : ∃ x, p = C x := by
  obtain ⟨w, hw, hp', hn⟩ := (hc.frequently.and_eventually
    (hp.and (norm_eventually (k := k)))).exists
  refine ⟨eval 0 p, eq_of_infinite_eval_eq _ _ ?_⟩
  let f (n : ℕ) : k := n * c w
  have hi : Function.Injective f := fun _ _ h =>
    Nat.cast_injective (mul_right_cancel₀ hw h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n, rfl⟩
  change eval _ p = eval _ (C _)
  rw [eval_C]
  induction n with
  | zero => simp only [f, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have he : (normChar W k w)⁻¹ * (f (n+1) - c w) = f n := by
      simp only [f, hn, inv_one, one_mul, Nat.cast_add, Nat.cast_one, add_mul, add_sub_cancel_right]
    rw [← ih, ← coe_aeval_eq_eval]
    conv_lhs => rw [← hp', ← AlgHom.comp_apply, aeval_action, he, coe_aeval_eq_eval]

variable {G : Type} [Group G]

/-- Comparison away from the coefficient prime. -/
def comparison (hc : IsParameter c) (i : W →* G) : Comparison k G W k[X] where
  J := W
  small := 𝓝 1
  τ := i
  t := action c
  π := i
  s := action c
  d := derivative'
  L := k
  eps := aeval 0
  rigidity p hp := by
    obtain ⟨x, rfl⟩ := hc.const p hp
    exact ⟨derivative_C, fun w => (action c w).commutes _, ⟨_, rfl⟩⟩

section Exponential

variable {V : Type} [AddCommGroup V] [Module k V]
  {n : Type} [Fintype n] [DecidableEq n] (b : Basis n k V)

private def matHom (S : Type) [CommRing S] [Algebra k S] :
    Module.End k V →+* Matrix n n S where
  __ := (mat S b b).toAddMonoidHom
  map_one' := mat_id _
  map_mul' _ _ := mat_comp b _ _

/-- The polynomial exponential matrix exp(XN). -/
def Y (N : Module.End k V) : Matrix n n k[X] :=
  IsNilpotent.exp ((X : k[X]) • mat k[X] b b N)

variable {N : Module.End k V} (hN : IsNilpotent N)

include hN

omit [CharZero k] in
private theorem nil : IsNilpotent ((X : k[X]) • mat k[X] b b N) :=
  (hN.map (matHom b k[X])).smul _

theorem Y_inv : MatInv (Y b N) :=
  ⟨_, (nil b hN).exp_mul_exp_neg_self, (nil b hN).exp_neg_mul_exp_self⟩

theorem Y_eval (x : k) :
    (Y b N).map (aeval x) = mat k b b (endExp (x • N)) := by
  let := Module.compHom V (algebraMap ℚ k)
  change (aeval x).mapMatrix (IsNilpotent.exp _) = (matHom b k) (IsNilpotent.exp _)
  rw [(nil b hN).map_exp, (hN.smul _).map_exp]
  congr 1
  change ((X : k[X]) • mat k[X] b b N).map (aeval x) = mat k b b (x • N)
  rw [_root_.map_smul, ← map_mat (aeval x)]
  ext
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_mul, aeval_X]

theorem Y_deriv :
    (Y b N).map derivative' = Y b N * mat k[X] b b N := by
  let D := mat k[X] b b N
  let d : (Matrix n n k[X]) →+ _ := derivative.toAddMonoidHom.mapMatrix
  have h : d ((X : k[X]) • D) = D := by
    ext i j : 1
    change derivative ((X : k[X]) * C _) = C _
    rw [derivative_mul, derivative_X, derivative_C, mul_zero, one_mul, add_zero]
  have hc : Commute (d ((X : k[X]) • D)) ((X : k[X]) • D) := by
    rw [h]
    exact (Commute.refl D).smul_right _
  exact ((nil b hN).deriv_exp d (deriv_mul derivative') hc).trans
    (congrArg ((Y b N) * ·) h)

end Exponential

omit [CharZero k] in
private theorem poly_ext [Infinite k] {m n : Type} {A B : Matrix m n k[X]}
    (h : ∀ x : k, A.map (aeval x) = B.map (aeval x)) :
    A = B := by
  ext i j : 1
  apply Polynomial.funext
  intro x
  rw [← coe_aeval_eq_eval]
  exact Matrix.ext_iff.mpr (h x) i j

theorem Realizes.frame {V : FRep k G} {D : WD k W} {i : W →* G}
    (h : Realizes c (V.comp i) D) (hc : IsParameter c) :
    Nonempty ((comparison hc i).Frame V D) := by
  change ∃ e : D ≃ₗ[k] V, ∀ w x,
    V.ρ (i w) (e x) = e (endExp (c w • D.N) (D.r.ρ w x)) at h
  obtain ⟨e, he⟩ := h
  let b := finBasis k D
  let b' := finBasis k V
  let Z := mat k[X] b b' e.toLinearMap * Y b D.N
  have ev (x : k) : Z.map (aeval x) =
      mat k b b' (e.toLinearMap ∘ₗ endExp (x • D.N)) := by
    unfold Z
    rw [mat_comp b, Matrix.map_mul, Y_eval b D.nilpotent, map_mat]
  have hw (w : W) : mat k[X] b' b' (V.ρ (i w)) * Z.map (action c w)
      = Z * mat k[X] b b (D.r.ρ w) := by
    have : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
    apply poly_ext
    intro x
    have ha : (Z.map (action c w)).map (aeval x) =
        Z.map (aeval ((normChar W k w)⁻¹ * (x - c w))) := by rw [← aeval_action]; rfl
    rw [Matrix.map_mul, ha, ev, Matrix.map_mul, map_mat, map_mat, ev,
      ← mat_comp, ← mat_comp]
    congr 1
    ext y
    change V.ρ (i w) (e _) = e _
    rw [he, commute_exp_smul D.nilpotent D.nilpotent _ (normChar W k w) (D.relation w),
      exp_smul_add D.nilpotent, mul_comm _ (normChar W k w), mul_inv_cancel_left₀,
      add_sub_cancel]
    exact zpow_ne_zero _ (cast_q_ne_zero W)
  refine ⟨{
    m := _
    n := _
    b := b'
    c := b
    Y := Z
    inv := (mat_inv e).mul (Y_inv b D.nilpotent)
    smooth := ?_
    weil := hw
    mono := ?_
  }⟩
  · change ∀ᶠ w in 𝓝 (1 : W),
      mat k[X] b' b' (V.ρ (i w)) * Z.map (action c w) = Z
    filter_upwards [D.openKer.eventually] with w hew
    change D.r.ρ w = LinearMap.id at hew
    rw [hw, hew, mat_id, Matrix.mul_one]
  · change Z.map derivative' = Z * mat k[X] b b D.N
    unfold Z
    rw [deriv_mul, deriv_mat, Matrix.zero_mul, zero_add, Y_deriv b D.nilpotent,
      Matrix.mul_assoc]

end OAI.NumberTheory.Langlands.LocalWD.Away
