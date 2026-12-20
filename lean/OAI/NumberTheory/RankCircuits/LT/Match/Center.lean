module
public import OAI.NumberTheory.RankCircuits.LT.Match.Disjoint
public import OAI.NumberTheory.RankCircuits.LT.Base.Fixed

/-! Matching after central twists. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def bell : Amp (Ade E)ˣ →⋆ₐ[ℂ] Amp (GL2 (Ade E)) :=
  pushHom GL2.scalar GL2.continuous_scalar

lemma scalar_commute (z : (Ade E)ˣ) (A : Amp (GL2 (Ade E))) :
    Commute (point (GL2.scalar z)) A :=
  (within_point _).commute A.within_univ (by rintro _ rfl y _; exact GL2.scalar_commute ..)

lemma bell_commute (C : Amp (Ade E)ˣ) (A : Amp (GL2 (Ade E))) : Commute (bell C) A :=
  (C.within_univ.push GL2.scalar).commute_of_point
    (by rintro _ ⟨_,_,rfl⟩; exact scalar_commute ..)

variable (t : Flight F E)

lemma continuous_send : Continuous t.NAU :=
  Units.continuous_map (by exact Ade.continuous_normMap _)

def carry : Amp (Ade E)ˣ →⋆ₐ[ℂ] Amp (Ade F)ˣ :=
  pushHom t.NAU (continuous_send t)

lemma norm_fold (z : (Ade E)ˣ) :
    ↑(bfold (Ade.mapU t.job) t.d z : (Ade E)ˣ) = Ade.map t.i (t.NAU z) := by
  change _ = Ade.map t.i (t.NA z)
  rw [t.i_NA, ← bfold_comm]
  exact map_bfold (Units.coeHom (Ade E)) (σ := Ade.mapU t.job) (τ := Ade.map t.job) (fun _ => rfl) t.d z

lemma ring_both {A : Amp (GL2 (Ade E))} {B : Amp (GL2 (Ade F))}
    (h : t.Matches A B) (Z : Amp (Ade E)ˣ) :
    t.Matches (A * bell Z) (B * bell (carry t Z)) := by
  rw [← (bell_commute _ A).eq, ← (bell_commute _ B).eq]
  apply Flight.Matches.iff.mpr
  intro f hf
  simp only [bell, carry, pushHom_apply]
  rw [mul_apply _ _ (by fun_prop), mul_apply _ _ (by fun_prop),
      push_apply _ GL2.continuous_scalar (by fun_prop),
      push_apply _ GL2.continuous_scalar (by fun_prop),
      push_apply _ (continuous_send t) (by fun_prop)]
  refine congrArg _ (funext fun z => ?_)
  simp only [t.castUp_scalar_mul, norm_fold, t.castDown_scalar_mul]
  let b := Ade.map t.i (t.NAU z)
  exact h.eval (f := fun p => f (b * p.1, b^2 * p.2)) (by fun_prop)

end OAI.NumberTheory.RankCircuits.LT.Match
