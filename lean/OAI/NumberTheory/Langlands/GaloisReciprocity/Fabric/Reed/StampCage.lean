module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampMap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampGamma
public import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl

/-!
# Stamping cages; at broad widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

section

variable {C : Ac} [Tensor C] (S : WireSys C) {U V X : C}

/-- Exchange first two tape factors. -/
def cable (U V X : C) : IsoA (U ⊗ₒ V ⊗ₒ X) (V ⊗ₒ U ⊗ₒ X) :=
  ((tBraid U (V ⊗ₒ X)).trans (tAssoc V X U)).trans ((tLeft V).iso (tBraid X U))

theorem cable_lcyl (U) (d : S.pred (V ⊗ₒ X)) :
    S.map (cable U V X).hom (S.ten.lcyl U d) = S.ten.cyl13 U d := by
  rw [cable, IsoA.trans_hom, IsoA.trans_hom, S.map_seq, S.map_seq, S.ten.braid_lcyl]
  rfl

theorem cable_cyl (V X) (k : S.pred U) :
    S.map (cable U V X).hom (S.ten.cyl (V ⊗ₒ X) k) =
      S.ten.lcyl V (S.ten.cyl X k) := by
  have e : S.map (tBraid U (V ⊗ₒ X)).hom (S.ten.cyl (V ⊗ₒ X) k) = S.ten.lcyl _ k := rfl
  rw [cable, IsoA.trans_hom, IsoA.trans_hom, S.map_seq, S.map_seq, e,
    S.ten.assoc_lcyl, ← S.ten.braid_lcyl, S.ten.lcyl_map]
  rfl

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

omit [A.Valid] in
theorem Fits.cage {r : Reed A} [r.M.R.IsDense] [r.M.R.FormComplete]
    {x : r.Pan X} {p} (hx : r.Fits p x) {U} (k : (duo T).pred U) :
    r.Fits p (r.M.cagePan k x) := by
  rw [r.M.cagePan_widen hx.bound]
  exact (hx.lcyl _).widen _

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [GammaAPI] [HaveDiagLength] [T.ProductLaws]
  [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete]
  {p : Profile T.K} {x : r.Pan X} {w : NNReal}

theorem stamp_widen_const (hx : r.Fits p x) (hw : p.mass ≤ w)
    {d : (duo T).pred X} (hd : (T.const r.y).mem d) :
    r.stamp w (x.widen (r.M.cut d)) =
      r.stamp w x ⊔ (duo T).ten.lcyl (A.tapeWire w) d := by
  have lower : T.SlopeLower r.y d 0 := by
    intro y _
    rw [zero_mul, EReal.coe_zero, add_zero, T.d_eq_zero.mpr hd]
    exact T.d_nonpos _ _
  have sec : r.sec w d = _ := (A.gammaLaws r.y w.prop).of_const hd
  rw [r.stamp_widen hw hx, r.generated hw lower (by rwa [add_zero]),
    ← r.stamp_slot_broad hw, sup_assoc, sec,
    sup_eq_right.mpr (r.stamp_mono w (r.woven_slot p X) hx.woven hx.le), sup_comm]

theorem stamp_cage (hx : r.Fits p x) (hw : p.mass ≤ w)
    {U} {k : (duo T).pred U} (hk : (T.const r.y).mem k) :
    r.stamp w (r.M.cagePan k x) =
      (duo T).map (cable U (A.tapeWire w) X).hom
        ((duo T).ten.lcyl U (r.stamp w x) ⊔ (duo T).ten.cyl (A.tapeWire w ⊗ₒ X) k) := by
  rw [r.M.cagePan_widen hx.bound,
    r.stamp_widen_const (hx.lcyl _) hw ((T.const r.y).cyl _ hk),
    r.stamp_lcyl _ _ hx.woven,
    (duo T).map_sup, cable_cyl, cable_lcyl]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
