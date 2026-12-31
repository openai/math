module

public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.Placement.Joint
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.NumberTheory.Langlands.Tensor.Diag

/-! # Closure for Placement -/

namespace OAI.NumberTheory.Langlands.Tensor
namespace Placement

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

lemma singled (p : Price X K) : Singled p := by
  classical
  intro Y α _ A t y
  let s := A.support.erase y
  let r : ↥s → Y := Subtype.val
  let B : Format Y ((z : ↥s) → A.Key (r z)) := Format.legs r
  let j a := (A.key y a, A.code r a)
  have e (x a b) : (leg y B).eqAt x (j a) (j b) ↔ A.eqAt x a b := by
    simp only [leg, Format.prod_eqAt, Format.single_eqAt, j, B, Format.legs_eqAt,
      Format.code_apply, A.key_eq]
    refine ⟨fun h => ?_, fun h => ⟨fun e => e ▸ h, fun _ e => e.symm ▸ h⟩⟩
    by_cases ha : x ∈ A.support
    swap; · exact A.on_support ha _ _
    rcases eq_or_ne x y with rfl | hn
    · exact h.1 rfl
    exact h.2 ⟨x, Finset.mem_erase.mpr ⟨hn, ha⟩⟩ rfl
  refine ⟨_, _, inferInstance, inferInstance, B, pad j t, ?_, ?_⟩
  · intro h
    obtain ⟨a,b,h⟩ := Format.mem_support.mp h
    refine h ((Format.legs_eqAt ..).mpr (fun z ez => ?_))
    exact ((Finset.mem_erase.mp z.2).1 ez).elim
  · intro f
    refine congrArg p (Test.pad j (Pads.pad t j ?_))
    intro x a b
    simp [e]

lemma fold (hp : p.Law τ) (hz : τ.side = 0) (s : Finset X) (hs : s.Nonempty)
    {α} [Finite α] (A : Format X α) (h : A.On s) (t v : α → K) :
    p.eval A (t+v) ≤ max (p.eval A t) (p.eval A v) + ↑(p.width τ s * Real.log 2) := by
  let u : Bool → α → K := fun b => if b then t else v
  rw [show t + v = fun i => ∑ᶠ b, u b i from funext fun i => by
    simp [u, finsum_eq_sum_of_fintype]]
  refine (hp.sum_le s hs h u).trans ?_
  rw [hz, mul_zero, add_zero]
  have hu : ∀ b, p.eval A (u b) ≤ max (p.eval A t) (p.eval A v)
    | true => le_max_left _ _
    | false => le_max_right _ _
  simpa using soft_le (hp.width_nonneg s) hu

lemma rules (hp : p.Law τ) (hz : τ.side = 0) : Rules p τ where
  toLaw := hp
  same := hp.gap_self
  symm := p.gap_comm τ
  act_int x C t M := by
    refine (hp.matrix x _ C t).trans (add_le_of_nonpos_right ?_)
    rw [τ.op_nonarch hz, τ.vec_le_nonarch hz]
    have nat (n : ℕ) : τ.charge (n : K) ≤ 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        exact (τ.charge_add_nonarch hz _ _).trans (max_le ih τ.charge_one.le)
    intro z
    simp only [Matrix.of_apply]
    cases M z.1 z.2 with
    | ofNat n => simpa using nat n
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, Int.cast_neg, Int.cast_natCast,
        τ.charge_neg]
      exact nat (n+1)
  wire R _ _ x y := by rw [hp.diag_one, hz, add_zero]; rfl
  fold := fold hp hz

end Placement

public theorem placementAPI : PlacementAPI where
  eval_convex := by
    intro _ _ _ _ _ hp hz _ _ _ A t x y z a b ha hb hab hx hy
    have : b = 1 - a := by linarith only [hab]
    subst b
    exact Placement.convex (Placement.rules hp hz) (Placement.singled _) x y z ha
      (sub_nonneg.mp hb) hx hy A t

end OAI.NumberTheory.Langlands.Tensor
