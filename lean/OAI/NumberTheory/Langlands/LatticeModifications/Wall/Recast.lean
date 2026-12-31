module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Build
public import OAI.NumberTheory.Langlands.WallPolicy

/-!
# Retagging a model
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Model

variable {U : Trait S}

/-- Recast a given model with new tags, preserving all fees. -/
structure Recast (X : Model O T) (Y : Model O U) where
  iso : Y.space ≅ X.space
  over : iso.hom ≫ X.map = Y.map
  special : Special.Map (.refl O) Y.special X.special
  sp : special.map ≫ X.spIncl = Y.spIncl ≫ iso.hom
  fee : VDivR X.farm.param →ₗ[ℝ] VDivR Y.farm.param
  eval (A : ValEnv R.k) (y : Y.space A.R) (hy hx d) :
    VDivR.eval A y hy (fee d) = VDivR.eval A (iso.hom.app y) hx d
  scalar : fee (VDivR.scalar _) = VDivR.scalar _
  valid :
    (⟨fee,_,special.gdMap⟩ : X.farm.Transplant Y.farm).OK
  yielding {d} : X.Yielding d → Y.Yielding (fee d)

namespace Recast

variable {X : Model O T} {Y : Model O U} (f : Recast X Y)

abbrev transplant : X.farm.Transplant Y.farm :=
  ⟨f.fee,_,f.special.gdMap⟩

lemma ok : f.transplant.OK := f.valid

lemma cl (d) : Y.farm.cl (f.fee d) = EPicR.pull f.special.gdMap (X.farm.cl d) :=
  f.ok.cl d

lemma param {A} (y : Y.space A) :
    X.farm.param.val (f.iso.hom.app y) = Y.farm.param.val y := by
  change (O.param T).val ((f.iso.hom ≫ X.map).app y) = (O.param T).val (Y.map.app y)
  rw [f.over]

lemma captures {d} {h} (e : X.Captures h d) :
    Y.Captures h (f.fee d) := by
  funext A y
  have hx : X.farm.param.val (f.iso.hom.app y.1) ≠ 0 := by
    erw [f.param]; exact y.2
  refine (f.eval A y.1 y.2 hx d).trans
    ((congrFun (congrFun e A) ⟨_,hx⟩).trans ?_)
  exact congrArg (h A) (Subtype.ext (congrArg (·.app y.1) f.over))

end Recast
end Model

namespace Crewed

class RecastAPI (S : Shape R) : Prop where
  retag {O : Layer S} {T : Trait S} {N : Precision S} {X : Model O T}
    (x : X.Nice) (s : X.Loose N) (U : Trait S) (P : Precision S)
    (h : ∀ j, Precision.power Polynomial.X (N j) ∣ U.q j - T.q j)
    (h' : ∀ j, Precision.power (Polynomial.X : Polynomial R.k) (N j) ∣
      Precision.power Polynomial.X (P j)) :
    ∃ Y : Model O U, Y.Nice ∧ Y.Loose P ∧ Nonempty (X.Recast Y)

open Polynomial in
lemma RecastAPI.recast [RecastAPI S] {M : Model O 0} (x : M.Nice)
    (s : M.Loose (fun _ => some 1)) (T : Trait S) (N : Precision S) :
    ∃ Y : Model O T, Y.Nice ∧ Y.Loose N ∧ Nonempty (M.Recast Y) := by
  refine RecastAPI.retag x s T N (fun j => ?_) (fun j => ?_)
  · change X ^ (1:ℕ) ∣ T.q j - 0
    rw [sub_zero,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,T.vanishes]
  · change X ^ (1:ℕ) ∣ _
    cases N j with
    | none => exact dvd_zero _
    | some n => exact pow_dvd_pow X n.pos

end Crewed

alias Model.Nice.retag := Crewed.RecastAPI.retag
alias Model.Nice.recast := Crewed.RecastAPI.recast

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
