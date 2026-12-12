module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI
public import OAI.NumberTheory.Transcendence.Eff.AlgOps

/-!
# Working over a PI oracle

Use `letI := piRep x` and `eff_have := PIAPI.setup ι x`; thus
complex numbers are represented as fractions in the coordinates of x.
Assume effective ring operations on qbar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

@[implicit_reducible]
def piRep {ι : Type} [ERep ι] (x : ι → ℂ) : ERep ℂ :=
  ⟨inPI x⟩

lemma PIAPI.setup [PIAPI] : Can (
    ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    ringOps qbar ⟶ₑ finData ι ⟶ₑ PIOracle x ⟶ₑ
    letI := piRep x
    fieldOps ℂ ∧ₑ decEqE ℂ ∧ₑ getE (algebraMap qbar ℂ) ∧ₑ getE x) := by
  eff_intro ι _ _ x _ _ h
  let := piRep x
  eff_have alg : getE (algebraMap qbar ℂ)
  · eff_change INPUT z : qbar, inPI x z
    eff_apply PIAPI.alg
    eff
  eff_split
  · eff_split
    · eff_split
      · eff_split
        · eff_split
          · eff_change getE (algebraMap qbar ℂ 0)
            eff
          · eff_intro (a,p) (b,q)
            eff_change inPI x (a+b)
            eff_apply PIAPI.add
            · eff
            · eff_apply p
            · eff_apply q
        · eff_split
          · eff_change getE (algebraMap qbar ℂ 1)
            eff
          · eff_intro (a,p) (b,q)
            eff_change inPI x (a*b)
            eff_apply PIAPI.mul
            · eff
            · eff_apply p
            · eff_apply q
      · eff_change ALL a, inPI x a ⟶ₑ inPI x (-a)
        eff_apply PIAPI.neg; eff
    · eff_change ALL a, inPI x a ⟶ₑ inPI x a⁻¹
      eff_apply PIAPI.inv
      · eff
      · eff_apply h
  eff_split
  · eff_intro (a,p) (b,q)
    eff_apply PIAPI.eq ι x a b
    · eff
    · eff_apply h
    · eff_apply p
    · eff_apply q
  eff_split
  · eff_apply alg
  · eff_change INPUT i, inPI x (x i)
    eff_apply PIAPI.coord; eff

end OAI.NumberTheory.Transcendence.Effective
