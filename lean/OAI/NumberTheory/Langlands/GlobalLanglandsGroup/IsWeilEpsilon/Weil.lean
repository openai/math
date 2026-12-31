module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Line
public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.Param.LocalBrauer

/-!
# Uniqueness and inheritance for Weil epsilon

The induction axiom determines epsilon on all Weil parameters.
It also propagates existence from a field to any extension.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsWeilEpsilon

open Line

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ψ : AddCharacter K} {e : Param (LocalWeil K) → MerUnits}

private def hom (h : IsWeilEpsilon ψ e) :
    Param (LocalWeil K) →+ Additive MerUnits where
  toFun P := .ofMul (e P)
  map_add' := h.add
  map_zero' := by
    have z : e 0 = 1 := by simpa using (h.add 0 0).symm
    rw [z]; rfl

public lemma unique [LocalReciprocity] (h : IsWeilEpsilon ψ e)
    {d} (h' : IsWeilEpsilon ψ d) : e = d := by
  have eq : hom h = hom h' := by
    apply Param.local_brauer_ext
    · exact (h.line 1).trans (h'.line 1).symm
    · intro L _ _ _ f hf χ
      obtain ⟨φ,ht⟩ := exists_trace ψ f hf
      exact (h.indLine f hf χ ht).trans (h'.indLine f hf χ ht).symm
  funext P
  exact DFunLike.congr_fun eq P

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {φ : AddCharacter L}

private lemma ratio (h : IsWeilEpsilon ψ e) (f : ClosureHom K L) (hf : Continuous f.base)
    (ht : Trace ψ φ f) (χ η : LocalChar L) :
    e (χ.toParam.ind (LocalWeil.map f hf)) / e (η.toParam.ind (LocalWeil.map f hf)) =
      χ.epsilon φ / η.epsilon φ := by
  simpa using congrArg₂ (· / ·) (h.indLine f hf χ ht) (h.indLine f hf η ht)

public lemma induced (h : IsWeilEpsilon ψ e) (f : ClosureHom K L) (hf : Continuous f.base)
    (ht : Trace ψ φ f) :
    IsWeilEpsilon φ (fun P => e (P.ind (LocalWeil.map f hf)) *
      ((1 : LocalChar L).epsilon φ / e (Param.ind 1 (LocalWeil.map f hf))) ^ P.dim) where
  add P Q := by rw [Param.ind_add,h.add,Param.dim_add,pow_add,mul_mul_mul_comm]
  line χ := by
    rw [LocalChar.dim_toParam,pow_one,← mul_div_assoc, ← div_mul_eq_mul_div,h.indLine f hf χ ht,
      div_mul_cancel]
  indLine g hg χ _ ht' := by
    erw [Param.dim_ind _ (good _ _),Param.dim_ind _ (good _ _),
      LocalChar.dim_toParam, Param.dim_one,mul_div_mul_right_eq_div,
      ind_trans,ind_trans,h.indLine _ _ χ (ht.comp ht' hf hg)]

variable [LocalReciprocity]

public lemma ind (h : IsWeilEpsilon ψ e) {d} (h' : IsWeilEpsilon φ d)
    (f : ClosureHom K L) (hf : Continuous f.base) (ht : Trace ψ φ f)
    {P Q : Param (LocalWeil L)} (hd : P.dim = Q.dim) :
    e (P.ind (LocalWeil.map f hf)) / e (Q.ind (LocalWeil.map f hf)) = d P / d Q := by
  simp only [h'.unique (h.induced f hf ht),hd,mul_div_mul_right_eq_div]

public lemma twist [LocalTate] (h : IsWeilEpsilon ψ e) (hψ : ψ ≠ 1)
    (P : Param (LocalWeil K)) (z : ℂ) :
    e (P.twist z) = (e P).translate z := by
  have a : IsWeilEpsilon ψ (fun Q => (e (Q.twist z)).translate (-z)) := by
    constructor
    · intro A B; rw [Param.add_twist,h.add,map_mul]
    · intro χ
      rw [LocalChar.twist_toParam,h.line,LocalTateAt.epsilon_mul_normPow _ hψ]
      simp
    · intro F _ _ _ f hf χ φ ht
      have hφ := Trace.ne_one ht hf hψ
      rw [← LocalChar.toParam_one, twist_ind_line, twist_ind_line,← map_div,
        h.ratio f hf ht, LocalTateAt.epsilon_mul_normPow _ hφ,
        LocalTateAt.epsilon_mul_normPow _ hφ, ← map_div]
      simp
  have w : e P = (e (P.twist z)).translate (-z) := congrFun (h.unique a) P
  rw [w, MerUnits.translate_translate,add_neg_cancel,MerUnits.translate_zero]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsWeilEpsilon
