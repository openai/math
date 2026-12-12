module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RMHS
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RDeligne
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-! Rationality on the de Rham side. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.OneMotive.Frame

open Matrix AGp Groups CategoryTheory

variable {M N : OneMotive qbar}
variable {n m : Type} [Fintype n] [Fintype m]
variable {σ : GalC}

lemma fixes_qbarPt (hσ : Fixes σ qbar) : qbarPt.map σ = qbarPt := by
  simp only [qbarPt]
  simp
  congr 1
  ext z
  exact hσ z

lemma dr_twist (f : M.Frame n) (hσ : Fixes σ qbar) (v : n → ℂ) :
    f.dr (twist σ v) = f.E.total.lieMap (s := qbarPt) (s' := qbarPt) σ (fixes_qbarPt hσ) (f.dr v) := by
  simp [dr, Module.Basis.equivFun_symm_apply]

lemma rat_of_dr {f : M.Frame n} {e : N.Frame m} {p : Matrix m n ℂ}
    (d : f.E.total ⟶ e.E.total)
    (hp : ∀ v, e.dr (p *ᵥ v) = d.d qbarPt (f.dr v)) :
    IsRationalPoint qbar p := by
  intro σ hσ
  refine mulVec_injective (funext fun w => ?_)
  obtain ⟨v,rfl⟩ := twist_surjective σ w
  apply e.dr.injective
  rw [← twist_matrix_mulVec, e.dr_twist hσ, hp, hp, f.dr_twist hσ, d_lieMap]

variable [DecidableEq n] {f : M.Frame n} {X : HSys n}

lemma Model.mem_dRSub_ker (h : f.Model X) (v : n → ℂ) :
    v ∈ X.dRSub (LinearMap.ker f.period) ↔ f.E.p.d qbarPt (f.dr v) = 0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [Matrix.mulVecLin_apply, h.proj]
    exact hw
  · obtain ⟨w,rfl⟩ := msurj_gl X.P v
    rw [h.proj]
    exact fun hw => ⟨w,hw,rfl⟩

lemma Model.defined_dRSub_ker (h : f.Model X) :
    DefinedOver qbar (SetLike.coe (X.dRSub (LinearMap.ker f.period))) := by
  intro σ hσ v hv
  refine (h.mem_dRSub_ker _).mpr ?_
  rw [f.dr_twist hσ, d_lieMap, (h.mem_dRSub_ker _).mp hv, map_zero]

variable [ExpTheory]

lemma Model.hasMHS (h : f.Model X) : X.HasMHS id f.mhs where
  act t := congrFun h.action t
  defined p := by
    change DefinedOver _ (SetLike.coe (X.dRSub (f.F p)))
    unfold F
    split_ifs
    · rw [RSys.dRSub, Submodule.map_top, LinearMap.range_eq_top.mpr (msurj_gl X.P)]
      exact definedOver_sub_top
    · exact h.defined_dRSub_ker
    · rw [RSys.dRSub, Submodule.map_bot]
      exact definedOver_sub_bot

lemma Model.mhs_spec [DeligneForOne] (h : f.Model X) :
    X.IsMHS id ∧ X.W id = f.W ∧ X.F id = f.F :=
  ⟨h.hasMHS.isMHS, DeligneForOne.filtrations h.hasMHS⟩

end OAI.NumberTheory.Transcendence.OneMotive.Frame
