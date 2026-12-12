module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Slant
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.KLocal
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.SlantProbe
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.YonedaOps

/-! Slant certificate via affine K-theory. -/

@[expose] public section
noncomputable section

open CategoryTheory Filter AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm Cell KTheory Stable

namespace Slant

variable {k : Type} [Field k] (D : System k) (Y : SmFT k) (j : ℕ)
local notation "A" => Cell.shift (single Y) (j:ℤ)

def fn (P : (SmFT k)ᵒᵖ ⥤ Cx.{0}) :
    (P.obj (op Y)).H (-(j:ℤ)) →+ (D.probe A).H P 0 :=
  (D.cl A P 0).comp (singleShiftH P Y (add_neg_cancel _)).symm.toAddMonoidHom

lemma nat {P Q} (f : P ⟶ Q) (x) :
    fn D Y j Q ((f.app _).H _ x) = (D.probe A).map f 0 (fn D Y j P x) := by
  simp [fn, System.map_cl]
  congr 1
  apply (singleShiftH Q Y (add_neg_cancel _)).injective
  rw [singleShiftH_trans, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

def eval [CharZero k] [hY : IsAffine Y.X] (hj : 0 < j) (M : RingKModel) :
    SlantProbe.Eval (D.probe A) Y j where
  fn := fn D Y j
  nat := nat D Y j
  surj := by
    intro x
    let t := globalizeMap k M.traceGL
    have aff : (A).AllAffine := fun _ => hY
    have surj : Function.Surjective (fn D Y j (Theory k M)) :=
      (D.k_iso M aff 0).2.comp (singleShiftH _ Y (add_neg_cancel _)).symm.surjective
    obtain ⟨y,hy⟩ := surj ((D.probe A).map t 0 x)
    obtain ⟨z,hz⟩ := (M.tau_bijective _ (show -(j:ℤ) ≠ 0 by omega)).2 y
    refine ⟨z,(D.tau M A 0).1 ?_⟩
    exact (nat D Y j t z).symm.trans ((congrArg _ hz).trans hy)

end Slant

theorem assemblyStepSlant : HasRingKModel → HasSystems → Slant := by
  rintro ⟨M⟩ _ k _ _ Y _ j hj L p x n
  obtain ⟨D⟩ := HasSystems.ne k
  filter_upwards [Moments.moment_all n,
    SlantProbe.slant (Slant.eval D Y j hj M) p (D.rep _ _ x)]
    with r moments ⟨B,ε,S,a,b,y,hB,hS,hb,w⟩
  obtain ⟨y,rfl⟩ := (D.rep _ _).surjective y
  refine ⟨Moments.weight r,B,ε,S,a,b,y,?_,?_,hB,hS,hb,?_⟩
  · simpa only [Moments.moment_eq,pow_one] using Moments.moment_one r
  · simpa only [Moments.moment_eq] using moments
  · apply (D.rep _ _).injective
    simp only [map_sum,map_rat_smul,System.rep_post]
    exact w

end OAI.NumberTheory.Transcendence.MixedTate.DAK
