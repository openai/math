module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jordan.Defs
public import OAI.NumberTheory.Langlands.FRep.FssWeil
public import OAI.NumberTheory.Langlands.FRep.Nilpotent.Nilpotent
import OAI.NumberTheory.Langlands.Jordan.Spectrum
import OAI.NumberTheory.Langlands.FRep.Recurrence

/-!
# Recovering unipotent kernels from apparently pointwise Jordan data
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild

open FRep WeilDegree

variable {k l W : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function Module End

section

variable {V : Type} [AddCommGroup V] [Module k V]

private lemma pow_unipotent (u : End k V) (hu : IsNilpotent (u - 1))
    {n : ℕ} (hn : 0 < n) (b : ℕ) (v : V) :
    ((u ^ n - 1) ^ b) v = 0 ↔ ((u - 1) ^ b) v = 0 := by
  let d := u - 1
  let g := ∑ i ∈ Finset.range n, u ^ i
  have hc : Commute g d := (geom_sum_mul u n).trans (mul_geom_sum u n).symm
  have hg (x : V) (hx : g x = 0) : x = 0 := by
    obtain ⟨t, ht⟩ := hu
    have hx' : (d ^ t) x = 0 := by rw [show d ^ t = 0 from ht]; rfl
    clear ht
    induction t generalizing x with
    | zero => simpa using hx'
    | succ t ih =>
      rw [pow_succ, mul_apply] at hx'
      have hd := ih _ (by rw [← mul_apply, hc.eq, mul_apply, hx, map_zero]) hx'
      have h1 : u x = x := sub_eq_zero.mp hd
      have hp (j : ℕ) : (u ^ j) x = x := by
        induction j <;> simp [pow_succ, *]
      simp only [g, LinearMap.sum_apply, hp, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul k, smul_eq_zero, Nat.cast_eq_zero,
        hn.ne', false_or] at hx
      exact hx
  have gp (j : ℕ) (x : V) (hx : (g ^ j) x = 0) : x = 0 := by
    induction j with
    | zero => simpa using hx
    | succ t ih => rw [pow_succ', mul_apply] at hx; exact ih (hg _ hx)
  rw [← show g * d = _ from geom_sum_mul u n, hc.mul_pow, mul_apply]
  exact ⟨gp _ _, fun h => by rw [show (d ^ b) v = 0 from h, map_zero]⟩

private lemma fact [FiniteDimensional k V] (A : (End k V)ˣ)
    (x : k) (b : ℕ) (v : V) :
    ((A.val - x • (1 : End k V)) ^ b) v = 0 ↔
      v ∈ (Jordan.ss A.val).eigenspace x ∧ (((Jordan.U A).val - 1) ^ b) v = 0 := by
  by_cases h : v ∈ (Jordan.ss A.val).eigenspace x
  · have hc : Commute (Jordan.S A).val (Jordan.U A).val :=
      congrArg Units.val (Jordan.commute_S_U A)
    have hA : A.val - Jordan.ss A.val = (Jordan.S A).val * ((Jordan.U A).val - 1) := by
      rw [mul_sub, mul_one, ← Units.val_mul, Jordan.S_mul_U, Jordan.coe_S]
    rw [Jordan.pow_shift_eq h, hA, (hc.sub_right (.one_right _)).mul_pow,
      mul_apply, and_iff_right h, ← Units.val_pow_eq_pow_val]
    exact map_eq_zero_iff _ ((isUnit_iff _).mp (Units.isUnit _)).injective
  · simp only [h, false_and, iff_false]
    intro hv
    exact h (by rw [Jordan.eigenspace_ss, mem_maxGenEigenspace]; exact ⟨b, hv⟩)

end

variable {X Y : FRep k W} (h : X.OpenKer)

def U (X : FRep k W) := Jordan.U (X.ρu (frob W))

lemma unipotent (X : FRep k W) : IsNilpotent ((U X).val - 1) := Jordan.unipotent_U _

def d : (X.fss h).Hom (X.fss h) :=
  ⟨(U X).val - 1, fun g =>
    (Jordan.commute_ss (B := X.ρ g)
      (congrArg Units.val (h.commute_U (frob W) g))).sub_left (.one_left _)⟩

private lemma dp (i : ℕ) (v : X) :
    (d h ^ i) v = (((U X).val - 1) ^ i) v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', mul_apply]
    exact congrArg (d h) ih

lemma nilpotent_d : IsNilpotent (d h) := by
  obtain ⟨n, hn⟩ := unipotent X
  exact ⟨n, by ext v; exact (dp h n v).trans (by rw [hn]; rfl)⟩

abbrev K (i : ℕ) := Nilpotent.kernel (d h) i

lemma kernel_count [DecidableEq k] (g : W) (hg : 0 < deg g) (x : k) (b : ℕ) :
    ((K h b).roots g).count x = Jordan.nullity (X.ρ g) x b := by
  let A := (K h b).ρ g
  have hs : IsSemisimple A :=
    Jordan.semisimple_of_injective ((X.fss h).subtype _).toLinearMap (fun _ => rfl)
      Subtype.val_injective (Jordan.semisimple_ss (X.ρ g))
  refine ((Jordan.semisimpleAt_of_semisimple hs x).nullity_eq_count_roots one_pos).symm.trans ?_
  rw [Jordan.nullity_one, Jordan.nullity_eq]
  let S := LinearMap.ker (((X.ρ g) - x • (1 : End k X)) ^ b)
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 0 < n ∧ deg g = n := ⟨(deg g).toNat, by omega, by omega⟩
  have hv (v : X) : v ∈ S ↔ Jordan.ss (X.ρ g) v = x • v ∧ (d h ^ b) v = 0 := by
    refine (fact (X.ρu g) x b v).trans ?_
    rw [mem_eigenspace_iff, h.U_eq, hn', zpow_natCast, Units.val_pow_eq_pow_val, dp,
      ← pow_unipotent _ (unipotent X) hn]
    rfl
  let e : eigenspace A x ≃ₗ[k] S :=
    { toFun := fun v => ⟨v.val.val, (hv _).2
        ⟨congrArg Subtype.val (mem_eigenspace_iff.mp v.property), v.val.property⟩⟩
      invFun := fun v => ⟨⟨v.val, ((hv _).1 v.property).2⟩,
        mem_eigenspace_iff.mpr (Subtype.ext (((hv _).1 v.property).1))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

lemma plus (x : X) : d h x + x = (U X).val x := sub_add_cancel _ _

lemma rep (g : W) (x : X) :
    X.ρ g x = (X.fss h).ρ g ((U X ^ deg g).val x) := by
  rw [U, ← h.U_eq]
  exact congrArg (fun y : (End k X)ˣ => y.val x) (Jordan.S_mul_U (X.ρu g)).symm

private lemma kernel_dim (b : ℕ) : (K h b).dim ≤ X.dim :=
  LinearMap.finrank_le_finrank_of_injective
    (f := ((X.fss h).subtype _).toLinearMap) Subtype.val_injective

include h in
lemma weil_iso [IsAlgClosed k] (h' : Y.OpenKer) {n : ℕ} (hx : X.dim ≤ n) (hy : Y.dim ≤ n)
    (hnull : ∀ g : W, 0 < deg g → deg g ≤ n → ∀ x b,
      Jordan.nullity (X.ρ g) x b = Jordan.nullity (Y.ρ g) x b) :
    X.Iso Y := by
  classical
  have hc (b : ℕ) : (K h b).char = (K h' b).char := by
    apply char_eq_of_roots_eq_bounded ((kernel_dim h b).trans hx) ((kernel_dim h' b).trans hy)
    intro g hg hgn
    ext x
    rw [kernel_count _ _ hg, kernel_count _ _ hg, hnull g hg hgn]
  obtain ⟨f, hf⟩ := Nilpotent.related_of_kernel_char (semisimple_fss h) (semisimple_fss h')
    (nilpotent_d h) (nilpotent_d h') hc
  have hf' : Semiconj f (U X).val (U Y).val := by
    intro x
    rw [← plus h, ← plus h', map_add, hf]
  refine ⟨Representation.Equiv.mk f.toLinearEquiv (fun g => LinearMap.ext fun x => ?_)⟩
  change f (X.ρ g x) = Y.ρ g (f x)
  rw [rep h, rep h', ← Jordan.semiconj_unit_zpow _ hf' (deg g) x]
  exact f.isIntertwining _ _ g _

end OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild
