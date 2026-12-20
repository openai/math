module

public import OAI.NumberTheory.ShaFiniteness.Statement
public import OAI.NumberTheory.ShaFiniteness.Descent.Frame

/-!
# Reading representatives and their restrictions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Descent
open Galois OAI.NumberTheory.RankCircuits.XL

variable {W : WeierstrassCurve ℚ} {K : Type} [Field K] [CharZero K]
  {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]

section
variable {L : Type} [Field L] [CharZero L]

open scoped Classical in
lemma act_eq_map (j : Ω →ₐ[ℚ] L) (P : PointsOf W Ω) :
    Reef.Pt.act j.toRingHom P =
      WeierstrassCurve.Affine.Point.map (W' := W.toAffine) j P := by
  apply Reef.Pt.ext
  · rw [Reef.Pt.act_eq_zero]
    cases P
    · exact iff_of_true rfl rfl
    · exact ⟨nofun,nofun⟩
  · rw [Reef.Pt.x_act]
    cases P
    · exact map_zero j.toRingHom
    · rfl
  · rw [Reef.Pt.y_act]
    cases P
    · exact map_zero j.toRingHom
    · rfl

lemma act_eq_galois (σ : Gal(Ω/K)) (P : PointsOf W Ω) :
    Reef.Pt.act σ.toAlgHom.toRingHom P = act W σ P := by
  change Reef.Pt.act ((σ.restrictScalars ℚ).toAlgHom.toRingHom) P = _
  rw [act_eq_map]
  cases P <;> rfl

end


open scoped Classical

def evalZ (σ : Gal(Ω/K)) : cocycles W K Ω →+ PointsOf W Ω where
  toFun a := a.val σ
  map_zero' := rfl
  map_add' _ _ := rfl

lemma evalZ_mul (a : cocycles W K Ω) (σ τ) :
    evalZ (σ * τ) a = evalZ σ a + Reef.Pt.act σ.toAlgHom.toRingHom (evalZ τ a) := by
  rw [act_eq_galois]
  exact a.property.2 σ τ

lemma evalZ_one (a : cocycles W K Ω) : evalZ 1 a = 0 := by
  have := evalZ_mul a 1 1
  erw [mul_one, act_eq_galois, act_one] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

lemma evalZ_cont (a : cocycles W K Ω) : IsLocallyConstant (fun σ => evalZ σ a) :=
  a.property.1

variable [IsAlgClosure K Ω]

lemma evalZ_coboundary (P : PointsOf W Ω) (σ : Gal(Ω/K)) :
    evalZ σ (coboundary W K Ω P) = Reef.Pt.act σ.toAlgHom.toRingHom P - P := by
  rw [act_eq_galois]
  rfl

lemma evalZ_resZ (a : cocycles W ℚ Qbar) (j : Qbar →ₐ[ℚ] Ω) (σ : Gal(Ω/K)) :
    evalZ σ (resZ W K j a) = Reef.Pt.act j.toRingHom (evalZ (resG K j σ) a) := by
  rw [act_eq_map]
  rfl


def mkH : cocycles W K Ω →+ H1 W K Ω := QuotientAddGroup.mk' _

lemma mkH_surjective : Function.Surjective (mkH : cocycles W K Ω →+ H1 W K Ω) :=
  QuotientAddGroup.mk'_surjective _

lemma mkH_eq_zero (a : cocycles W K Ω) :
    mkH a = 0 ↔ ∃ P : PointsOf W Ω,
      ∀ σ, evalZ σ a = Reef.Pt.act σ.toAlgHom.toRingHom P - P := by
  unfold mkH
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P,evalZ_coboundary P⟩
  · rintro ⟨P,hP⟩
    refine ⟨P,Subtype.ext (funext fun σ => ?_)⟩
    exact (evalZ_coboundary P σ).trans (hP σ).symm

lemma local_zero (a : cocycles W ℚ Qbar) (j : Qbar →ₐ[ℚ] Ω)
    (h : res W K j (mkH a) = 0) :
    ∃ P : PointsOf W Ω, ∀ σ : Gal(Ω/K),
      Reef.Pt.act j.toRingHom (evalZ (resG K j σ) a) = Reef.Pt.act σ.toAlgHom.toRingHom P - P := by
  simpa only [mkH_eq_zero, evalZ_resZ] using (show mkH (resZ W K j a) = 0 from h)

lemma sha_real {x} (h : x ∈ Sha W) :
    res W ℝ (embedding ℝ) x = 0 := congrArg Prod.fst h

attribute [local instance] primeFact

lemma sha_pad {x} (h : x ∈ Sha W) (p : Nat.Primes) :
    res W (Padic p.val) (embedding (Padic p.val)) x = 0 :=
  congrFun (congrArg Prod.snd h) p

end OAI.NumberTheory.ShaFiniteness.Descent
