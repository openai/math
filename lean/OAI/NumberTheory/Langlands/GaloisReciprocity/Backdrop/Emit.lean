module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rel

/-!
# Product sections as seat cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open FundamentalCurve Filter OrderDual
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (c : Backdrop T) (A : T.Atlas) [A.Valid] {C : B.R.N}

/-- For `x ≠ y`, read y-sections as width-wise emitting cuts on x.
Dummy value at negative widths. -/
def emit (x y : Bool) (Y : (T.prod Bool).pred C) (w : ℝ) :
    (c.seat A).Ecut (B.R.ofN C) w :=
  if hw : 0 ≤ w then toDual (T.fromAxis x (A.Γ y hw Y)).val else ⊥

variable {x y : Bool} {w : ℝ}

theorem emit_eq (hw : 0 ≤ w) (Y : (T.prod Bool).pred C) :
    c.emit A x y Y w = toDual (T.fromAxis x (A.Γ y hw Y)).val :=
  dite_eq_left hw

theorem mem_emit (hw : 0 ≤ w) (Y : (T.prod Bool).pred C) :
    T.D.sub.mem (X := A.wire hw ⊗ₒ C) (c.emit A x y Y w).ofDual := by
  rw [emit_eq _ _ hw]
  exact (T.fromAxis ..).property

theorem enter_emit [T.ProductLaws] (hxy : x ≠ y) (hw : 0 ≤ w) (Y : (T.prod Bool).pred C) :
    T.enter (X := A.wire hw ⊗ₒ C) x (c.emit A x y Y w).ofDual = A.Γ y hw Y := by
  rw [emit_eq _ _ hw]
  exact (T.enter_incl x (T.fromAxis ..)).trans (A.axis_fromAxis_Γ hxy hw Y)

open ArithmeticIntersections.Arith in
theorem rad_emit [GammaAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    (hxy : x ≠ y) (p : Nat.Primes) {v : ℝ} (hw : 0 ≤ w) (h : w ≤ v)
    (Y : (T.prod Bool).pred C) :
    (c.seat A).rad (B.R.ofN C) p w v (c.emit A x y Y v) = c.emit A x y Y w := by
  rw [emit_eq _ _ hw, emit_eq _ _ (hw.trans h)]
  let C₀ := B.R.ofN C
  let W := A.tape.T w
  let V := A.tape.T v
  have he : (W.tensor C₀).map (V.tensor C₀) (A.tape.radT p w v ▷ₐ C₀.obj) =
      (c.seat A).radixG C₀ p w v := by
    rw [Bundle.map_tensor, Bundle.map_aid]
    rfl
  have hh :
      T.unary.pre (A.rad p hw (hw.trans h) ▷ₐ C) (T.fromAxis x (A.Γ y (hw.trans h) Y)) =
        T.fromAxis x (A.Γ y hw Y) := by
    apply (T.axis x).injective
    rw [RawPP.Hom.app_pre, A.axis_fromAxis_Γ hxy, A.axis_fromAxis_Γ hxy,
      (A.gammaLaws y hw).rad h]
  unfold Seat.rad
  rw [← he]
  exact congrArg (fun z => toDual z.val) hh

/-- Peeling property of a peeler for all product sections. -/
structure PeelsSections (P : (c.seat A).Peeler) : Prop where
  carries {x y : Bool} (hxy : x ≠ y) {C : B.R.N} (Y : (T.prod Bool).pred C)
      {d e : ℝ} (he : 0 < e) {F : Profile c.sky.G} (hF : F.mass ≤ d - e) :
    P.Carries d e F (c.emit A x y Y d) (c.emit A x y Y e)

variable {c A}

theorem PeelsSections.rel {P : (c.seat A).Peeler} (hp : c.PeelsSections A P)
    (hxy : x ≠ y) (Y : (T.prod Bool).pred C) (F : Profile c.sky.G) :
    P.Rel F (c.emit A x y Y) (c.emit A x y Y) := by
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with e he
  have h := hp.carries (d := e + F.mass) hxy Y he (F := F) (by simp)
  unfold Seat.Peeler.Carries at h
  exact h.eventually (ge_mem_nhds hε)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
