module

public import OAI.NumberTheory.Langlands.ParamArchDefs
import OAI.NumberTheory.Langlands.ArchUnique
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Signs on the middle weight

A side remark of the Reciprocity statement in Paper 8.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Middle

open LocalWeil ArchBlock

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- The real parameters with given restriction weights form a list indexed
by k = 0, …, d. Traces distinguish them all; determinant distinguishes parity. -/
@[expose] public def Options (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (m : Multiset (ℤ × ℂ)) (s : ℂ) (d : ℕ) : Prop :=
  ∃ X : Fin (d+1) → Param (LocalWeil K),
    Function.Injective X ∧
    (∀ P, P.weights (archEmb K) = m ↔ P ∈ Set.range X) ∧
    (∀ k, (X k).char (j K) = d - 2*(k.val : ℂ)) ∧
    (∀ k l, (X k).det = (X l).det ↔ (-1 : ℂ)^k.val = (-1)^l.val) ∧
    ∃ (R : Param (LocalWeil K)) (L : Fin 2 → Param (LocalWeil K)),
      (0, s) ∉ R.weights (archEmb K) ∧
      (∀ e, (L e).weights (archEmb K) = {(0, s)} ∧ (L e).char (j K) = (-1)^e.val) ∧
      ∀ k, X k = R + ((d-k.val) • L 0 + k.val • L 1)

local notation "W" => LocalWeil K
local notation "σ" => archEmb K

variable (hr : absDegree K = 1) (s : ℂ)
include hr

private def line (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (s : ℂ) (e : Fin 2) : Param (LocalWeil K) :=
  (ArchBlock.real e s).param K

private lemma line_w (e : Fin 2) : (line K s e).weights σ = {(0, s)} :=
  Param.weights_param_archEmb (b := ArchBlock.real e s) hr.symm

private lemma line_j (e : Fin 2) : (line K s e).char (j K) = (-1)^e.val := by
  unfold line
  rw [char_param_j (by exact hr.symm)]
  simp [jChar, complexChar, ArchBlock.weights]

private lemma line_det (e : Fin 2) : (line K s e).det (j K) = (-1)^e.val := by
  have h : (line K s e).dim = 1 := dim_param (b := ArchBlock.real e s) hr.symm
  rw [← line_j hr s]
  nth_rw 2 [Param.eq_lineUnit_of_dim_eq_one h]
  simp

omit hr in
private lemma det_ext (P Q : Param W) (hw : P.weights σ = Q.weights σ)
    (hj : P.det (j K) = Q.det (j K)) : P.det = Q.det := by
  have h : P.comp (ofComplex K) = Q.comp (ofComplex K) := by
    rw [Param.comp_ofComplex, hw, Param.comp_ofComplex]
  have f (z) : P.det (ofComplex K z) = Q.det (ofComplex K z) := by
    simpa using congrArg (fun X => X.det z) h
  ext w
  induction w using arch_cases with
  | pos z => exact f z
  | neg _ z => rw [map_mul, map_mul, f, hj]

private lemma splitOff (P : Param W)
    (hw : ∀ a ∈ P.weights σ, a.2 = s) (d : ℕ)
    (hd : d = (P.weights σ).count (0, s)) :
    (∃ k ≤ d, P.char (j K) = (d : ℂ) - 2 * (k : ℂ)) ∧
    ∃ R : Param W, R.char (j K) = 0 ∧
      P.weights σ = R.weights σ + d • {(0, s)} := by
  subst d
  induction P using Param.arch_induction with
  | zero =>
    simp only [Param.weights_zero, Multiset.count_zero]
    exact ⟨⟨0, le_rfl, by simp⟩, 0, by simp, by simp⟩
  | block b hb =>
    rw [Param.weights_param_archEmb hb] at hw ⊢
    cases b with
    | complex => simp [ArchBlock.degree, hr] at hb
    | plane k z =>
      have he : ((plane k z).weights).count (0, s) = 0 := by
        have hp : (k.val : ℤ) ≠ 0 := by exact_mod_cast k.pos.ne'
        rw [Multiset.count_eq_zero]
        simp [ArchBlock.weights, eq_comm]
        omega
      have h : ((plane k z).param K).char (j K) = 0 :=
        (char_param_j hb).trans (by rfl)
      rw [he]
      exact ⟨⟨0, le_rfl, by simp [h]⟩, _, h, by simp [Param.weights_param_archEmb hb]⟩
    | real e z =>
      have : z = s := hw (0, z) (by simp [ArchBlock.weights])
      subst z
      simp only [ArchBlock.weights, Multiset.count_singleton_self]
      refine ⟨⟨e.val, by omega, ?_⟩, 0, by simp, by simp⟩
      change (line K s e).char _ = _
      rw [line_j hr]
      fin_cases e <;> norm_num
  | add P Q ih jh =>
    rw [Param.weights_add] at hw ⊢
    obtain ⟨⟨i, hi, ei⟩, A, ha, ea⟩ := ih fun a h => hw a (by simp [h])
    obtain ⟨⟨l, hl, el⟩, B, hb, eb⟩ := jh fun a h => hw a (by simp [h])
    rw [Multiset.count_add]
    refine ⟨⟨i+l, Nat.add_le_add hi hl, ?_⟩, A+B, by simp [ha, hb], ?_⟩
    · simp only [Param.char_add, Pi.add_apply, ei, el, Nat.cast_add]
      ring
    · rw [Param.weights_add, add_smul, add_add_add_comm (A.weights σ), ← ea, ← eb]

/-- All d+1 extensions at a real place, with fixed complex restriction.
Assume the restriction of a parameter is given, with common radial exponent. -/
public theorem options (P : Param W)
    (hw : ∀ a ∈ P.weights σ, a.2 = s) :
    Options K (P.weights σ) s ((P.weights σ).count (0, s)) := by
  generalize hd : (P.weights σ).count (0, s) = d
  obtain ⟨-, R, hR, eR⟩ := splitOff hr s P hw d hd.symm
  let X (k : Fin (d+1)) :=
    R + ((d - k.val) • line K s 0 + k.val • line K s 1)
  have hW (k) : (X k).weights σ = P.weights σ := by
    simp only [X, Param.weights_add, Param.weights_nsmul, line_w hr, ← add_smul,
      Nat.sub_add_cancel (show k.val ≤ d by omega), ← eR]
  have hJ (k) : (X k).char (j K) = d - 2 * (k.val : ℂ) := by
    simp [X, line_j hr, hR, nsmul_eq_mul, Nat.cast_sub (show k.val ≤ d by omega)]
    ring
  have hD (k) : (X k).det (j K) = R.det (j K) * (-1)^k.val := by
    simp only [X, Param.det_add, Param.det_nsmul, MonoidHom.mul_apply, MonoidHom.pow_apply, line_det hr]
    simp
  refine ⟨X, ?_, fun Q => ⟨fun hwQ => ?_, by rintro ⟨k, rfl⟩; exact hW k⟩, hJ, fun k l => ?_,
    R, line K s, ?_, fun e => ⟨line_w hr s _, line_j hr s _⟩, fun _ => rfl⟩
  · intro k l h
    have he : (X k).char (j K) = (X l).char (j K) := by rw [h]
    rw [hJ, hJ] at he
    simpa [Fin.ext_iff] using he
  · obtain ⟨k, hk, ek⟩ := (splitOff hr s Q (by rw [hwQ]; exact hw)
      d (by rw [hwQ, hd])).1
    refine ⟨⟨k, by omega⟩, Eq.symm (Param.ext_weights_j _ _ s (by rw [hwQ]; exact hw)
      (by rw [hwQ, hW]) ?_)⟩
    intro _
    rw [ek, hJ]
  · rw [← mul_right_inj' (R.det_ne_zero (j K)), ← hD, ← hD]
    exact ⟨fun h => by rw [h], det_ext _ _ (by rw [hW, hW])⟩
  · have hd' := hd
    rw [eR, Multiset.count_add] at hd'
    simpa [Multiset.count_nsmul] using hd'

/-- On the middle space by itself. -/
public theorem middle (d : ℕ) :
    Options K (d • {(0, s)}) s d := by
  let P := d • line K s 0
  have e : P.weights σ = d • {(0, s)} := by simp only [P, Param.weights_nsmul, line_w hr]
  have hw : ∀ a ∈ P.weights σ, a.2 = s := by
    rw [e]
    cases d <;> simp
  simpa [e, Multiset.count_nsmul] using options hr s P hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Middle
