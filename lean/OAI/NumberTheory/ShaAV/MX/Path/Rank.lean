module

public import OAI.NumberTheory.ShaAV.MX.Path.Space
public import OAI.NumberTheory.ShaAV.MX.Path.Key
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.ShaAV.MX.Loc.Rank

/-!
# Rank via simultaneous evaluation space

On retained coefficients, outputs in the space of simultaneous series
evaluations can be produced from a small-dimensional space: the probe
coefficients need only be taken up to the truncation length.
-/

public section
noncomputable section

open MvPowerSeries

namespace SAV.MX.Path

variable {X : AV} (b : X.ι → ℂ) (l n : ℕ)
variable {σ G : Type} (x : Bool × G → X.Arc (Unit ⊕ σ))
variable {w : σ → ℕ} {N k : ℕ}

local notation "I" => Row G w N k

/-- Both matrices represented with the same sections. -/
@[expose] def Comes (V : Bool → Matrix I I ℂ) : Prop :=
  ∀ j, ∃ F ∈ space b l x n, ∀ d i, V d i j = coeff (key i) (F (d,i.1.1))

local notation "E" => Fin k → X.forms (4^l*n)

private def output (e : E) (s : Bool × G) : Series σ :=
  ∑ i : Fin k, frameEval X b l n (x s) (e i) * MvPowerSeries.X (.inl ()) ^ i.val


private def readOut (d : Bool) : (E) →ₗ[ℂ] (I → ℂ) where
  toFun e i := coeff (key i) (output b l n x e (d,i.1.1))
  map_add' e e' := by
    have h s : output b l n x (e+e') s =
        output b l n x e s + output b l n x e' s := by
      simp only [output, Pi.add_apply, Submodule.coe_add,
        frameEval_add X _ _ _ _ (e _).property (e' _).property, add_mul,
        Finset.sum_add_distrib]
    ext
    simp [h]
  map_smul' c e := by
    have h s : output b l n x (c • e) s = c • output b l n x e s := by
      simp only [output, Pi.smul_apply, Submodule.coe_smul_of_tower,
        frameEval_smul X _ _ _ _ _ (e _).property, smul_mul_assoc, Finset.smul_sum]
    ext
    simp [h]

private lemma remainder (a : MvPowerSeries Unit ℂ) (k : ℕ) :
    ∃ c : Fin k → ℂ, MvPowerSeries.X () ^ k ∣
      a - ∑ i, c i • MvPowerSeries.X () ^ i.val := by
  refine ⟨fun i => coeff (Finsupp.single () i.val) a, X_pow_dvd_iff.mpr fun d hd => ?_⟩
  rw [map_sub, map_sum, Finset.sum_eq_single_of_mem (⟨_,hd⟩ : Fin k) (Finset.mem_univ _)]
  · dsimp only
    rw [coeff_smul, coeff_X_pow, show Finsupp.single () (d ()) = d by ext; simp,
      if_pos rfl, mul_one, sub_self]
  intro i _ hi
  rw [coeff_smul, coeff_X_pow, if_neg, mul_zero]
  intro h
  exact hi (Fin.ext (by change _ = d (); rw [h, Finsupp.single_eq_same]))

variable (w N k)

private lemma code {F} (h : F ∈ space b l x n) :
    ∃ e : E, ∀ (d : Bool) (i : I),
      coeff (key i) (F (d,i.1.1)) = readOut b l n x d e i := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨e,he⟩ := h₁
    obtain ⟨e',he'⟩ := h₂
    exact ⟨e+e', by simp [he,he']⟩
  | smul c _ _ h =>
    obtain ⟨e,he⟩ := h
    exact ⟨c • e, by simp [he]⟩
  | mem _ h =>
    obtain ⟨f,hf,a,rfl⟩ := h
    obtain ⟨c,hc⟩ := remainder a k
    let e : E := fun i => ⟨c i • f, Submodule.smul_mem _ _ hf⟩
    refine ⟨e, fun d i => ?_⟩
    change _ = coeff _ (output b l n x e _)
    rw [← sub_eq_zero, ← map_sub]
    refine X_pow_dvd_iff.mp ?_ _ (visible_key i).probe
    have hr := map_dvd (rename (Sum.inl (β := σ))) hc
    rw [map_pow, rename_X, map_sub, map_sum] at hr
    convert dvd_mul_of_dvd_right hr (frameEval X b l n (x (d,i.1.1)) f) using 1
    simp only [out, output, mul_sub, Finset.mul_sum, map_smul, map_pow, rename_X, e,
      frameEval_smul X _ _ _ _ _ hf, smul_mul_assoc, mul_smul_comm]

variable {b l n x w N k}

private lemma Comes.code {V : Bool → Matrix I I ℂ} (h : Comes b l n x V) (j) :
    ∃ e : E, ∀ d, readOut b l n x d e = (V d).col j := by
  obtain ⟨_,hf,hj⟩ := h j
  obtain ⟨e,he⟩ := Path.code b l n x w N k hf
  exact ⟨e, fun d => funext fun i => (he d i).symm.trans (hj d i).symm⟩

lemma rank_bound [Fintype I] [DecidableEq I]
    {V U : Bool → Matrix I I ℂ}
    (hV : Comes b l n x V) (hU : Comes b l n x U) (hid : V false = 1) :
    Fintype.card I + (U true - V true * U false).rank ≤
      k * Module.finrank ℂ (X.forms (4^l*n)) := by
  let read : Bool → (E) →ₗ[ℂ] (I → ℂ) := readOut b l n x
  choose e he using hU.code
  have hi (j) : ∃ f, read false f = Pi.single j 1 ∧ read true f = (V true).col j := by
    obtain ⟨f,hf⟩ := hV.code j
    refine ⟨f, (hf false).trans ?_, hf true⟩
    ext i
    simp [hid, Matrix.one_apply, Pi.single_apply]
  have h := Loc.kernel_rank (V true) (read false) (read true) hi e
  simp only [read, he, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  exact h

end SAV.MX.Path
