module

public import OAI.NumberTheory.Transcendence.Deep.Leading.GroupDlog
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive

/-! # Dlog global algebraic form -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

variable {K L : Type} [CommRing K] [CommRing L]

namespace AlgebraicGeometry.SFT

variable (X Y : SchFT K)

open LogSch LogFam

abbrev dlogDiff (X : SchFT K) : DiffSh (units X.X).log :=
  .rel (unitsMap X.π).log

/-- The closed logarithmic differential of a unit. -/
def dlog (u : Γ(X.X, ⊤)ˣ) : ((NΓ K).obj (op X)).E 1 :=
  (dlogDiff X).unitDlog u

lemma cycle_dlog (u : Γ(X.X, ⊤)ˣ) : ((NΓ K).obj (op X)).Cycle (X.dlog u) :=
  (dlogDiff X).cycle_unitDlog u

lemma dlog_one : X.dlog 1 = 0 :=
  (dlogDiff X).unitDlog_one

lemma dlog_mul (u v : Γ(X.X, ⊤)ˣ) : X.dlog (u * v) = X.dlog u + X.dlog v :=
  (dlogDiff X).unitDlog_mul u v

lemma dlog_eval (u : Γ(X.X, ⊤)ˣ) (x : X.X) :
    let D := dlogDiff X
    (D.cdga.cx.sectionEval (Sh.const _ Unit) x ()).f 1 (X.dlog u) =
      (D.stalk x).dlog₁ (unitRaw X.X u x) :=
  (dlogDiff X).unitDlog_eval u x

lemma map_dlog {X Y : SchFT K} (f : X ⟶ Y) (u : Γ(Y.X, ⊤)ˣ) :
    ((NΓ K).map f.op).f 1 (Y.dlog u) =
      X.dlog (Units.map f.hom.appTop.hom u) :=
  DiffSh.Allows.global_unitDlog (D := dlogDiff X) (E := dlogDiff Y) (f := f.hom)
    (Map.allows ((ofSFT _).map f)) u

lemma dlog_base (σ : K →+* L) (u : Γ(X.X, ⊤)ˣ) :
    ((NΓbase σ).app (op X)).f 1 (X.dlog u) =
      (X.baseChange (Sp.map σ)).dlog
        (Units.map (X.cart (Sp.map σ)).hom.appTop.hom u) :=
  DiffSh.Allows.global_unitDlog
    (D := dlogDiff (X.baseChange (Sp.map σ))) (E := dlogDiff X)
    (f := (X.cart (Sp.map σ)).hom) ((naiveCart σ).app X).allows u

lemma dlog_scalar (v : Γ(Sp K, ⊤)ˣ) : X.dlog (Units.map X.π.appTop.hom v) = 0 := by
  change (dlogDiff X).unitDlog _ = 0
  apply CxSh.section_ext
  rintro p ⟨⟩
  rw [map_zero, DiffSh.unitDlog_eval, ← unitsMap_unitRaw,
    PrelogSh.Map.rawMap_apply]
  change ((dlogDiff X).stalk p).gen (((dlogDiff X).stalk p).dlog _) = 0
  rw [show ((dlogDiff X).stalk p).dlog _ = 0 from
    Diff.rel_dlog ((unitsMap X.π).log.stalk p) _, map_zero]

attribute [local irreducible] DiffSpace.sections dlog

lemma dlog_div (u v : Γ(X.X, ⊤)ˣ) : X.dlog (u / v) = X.dlog u - X.dlog v :=
  eq_sub_iff_add_eq.mpr (by rw [← dlog_mul, div_mul_cancel])

lemma dlog_inv (u : Γ(X.X, ⊤)ˣ) : X.dlog u⁻¹ = - X.dlog u := by
  rw [← one_div, dlog_div, dlog_one, zero_sub]

lemma dlog_pow (u : Γ(X.X, ⊤)ˣ) (n : ℕ) : X.dlog (u^n) = n • X.dlog u := by
  induction n with
  | zero => rw [pow_zero, dlog_one, zero_smul]
  | succ n ih => rw [pow_succ, dlog_mul, ih, succ_nsmul]

end AlgebraicGeometry.SFT
