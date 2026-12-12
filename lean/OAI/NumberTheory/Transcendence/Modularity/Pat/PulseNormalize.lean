module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiParabolic
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic

/-!
# Normalizing by finite detection

Shared helper for symbol normalizations; scalar version.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open Arith Arith.Local GLAd

theorem scale_to_one (p : Primes) {I : Type} [Finite I] {f : I → ℂ} (h : f ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ i, Integral p (c * f i)) ∧ ∃ i, c * f i = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have : Nonempty I := ⟨j⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => pnorm p (f i))
  have hp := ((pnorm p).pos hj).trans_le (hi j)
  have hn : f i ≠ 0 := fun e => hp.ne' (by rw [e, map_zero])
  refine ⟨_, inv_ne_zero hn, fun k => ?_, i, inv_mul_cancel₀ hn⟩
  rw [Integral, map_mul, map_inv₀]
  exact (inv_mul_le_one₀ hp).mpr (hi k)

theorem Scalar.normalize (p : Primes) {H : Subgroup GLAd}
    (h : IsOpen (H : Set GLAd)) {I : Type} [Finite I]
    {x : I → Scalar H ℂ} (hx : x ≠ 0) :
    ∃ (c : ℂ) (y : I → Scalar H (OBar p)),
      (fun i => Scalar.map (oToC p) (y i)) = c • x ∧
      ∃ i, Scalar.map (IsLocalRing.residue _) (y i) ≠ 0 := by
  obtain ⟨B,hB⟩ := exists_detects h
  have hne : (fun t : I × B => (x t.1).val t.2.val) ≠ 0 := by
    intro e
    exact hx (funext fun i => Subtype.ext (hB.zero (x i).prop
      (fun a ha => congrFun e (i,⟨a,ha⟩))))
  obtain ⟨c,-,hi,⟨j,a⟩,he⟩ := scale_to_one p hne
  have lift (i) : ∃ y, Scalar.map (oToC p) y = c • x i := by
    obtain ⟨y,hy,ey⟩ := hB.descend (.trivial (OBar p) H (OBar p)) (oToC p)
      (fun _ _ => rfl) (oToC_injective p) (c • x i).prop
      (fun b hb => (hi (i,⟨b,hb⟩)).exists_oToC)
    exact ⟨⟨y,hy⟩,Subtype.ext ey⟩
  choose y hy using lift
  refine ⟨c,y,funext hy,j,fun h => ?_⟩
  have hv : (y j).val a.val = 1 := by
    apply oToC_injective p
    rw [map_one]
    exact (congrFun (congrArg Subtype.val (hy j)) a.val).trans he
  have hz : IsLocalRing.residue _ ((y j).val a.val) = 0 :=
    congrFun (congrArg Subtype.val h) a.val
  rw [hv, map_one] at hz
  exact one_ne_zero hz

end OAI.NumberTheory.Transcendence.Modularity.Pat
