module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Unary
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Splice
import OAI.NumberTheory.Langlands.ED.Reflect
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI

/-!
# Tape compatibility of the booth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

section
variable {C : Ac.{0}} [Tensor C] [Abel C]
  {k : Type} [Field k] [Algebra K0 k] (k₀ : Scalars C k)

private theorem eff_chord : (chord k₀).Effective where
  scalar_add _ _ _ := by simp [chord]
  scalar_mul a b X := by
    simp only [chord]
    rw [mul_comm, map_mul, map_mul]
    exact tScalar_seq ..
  scalar_one X := by simp [chord]; exact tScalar_aid ..
  natural _ _ _ _ := tScalar_nat ..
  realization := ⟨{
    cat := C
    j := AF.id _
    bijective _ _ := Function.bijective_id
    short_iff _ _ := Iff.rfl
    retract := fun {_ Z} _ _ _ => ⟨Z, ⟨IsoA.refl Z⟩⟩
    ext_or_ker := .inl (fun {_ _ Z} _ _ _ => ⟨Z, ⟨IsoA.refl Z⟩⟩)
  }⟩

private theorem tensor_chord [TensorExact C] : (chord k₀).PreservesTensor :=
  ⟨fun X => ⟨fun _ _ => (tScalar_tensor_right ..).symm, tLeft_exact X⟩,
   fun Y => ⟨fun _ _ => (tScalar_tensor_left ..).symm, tRight_exact Y⟩⟩
end

lemma tint_exact : ((tint L).F.toAF.seq L.H.obj).Exact := by
  let m := (L.horiz false).realize
  exact .of_seq (B.R.exact_nObj.of_iso m.cAI.symm) m.faithfulC

variable [Algebra K0 B.k] (g : Glaze B)

lemma tint_preserves :
    (chord (enamel B)).Preserves (ink (tint L) (enamel B)).target (tint L).F.toAF :=
  ⟨fun a X => L.map_scalar X (algebraMap K0 B.k a), tint_exact L⟩

include g

lemma enlarger_preserves :
    (ink (tint L) (enamel B)).target.Preserves (Scalar.target B.scalar)
      (enlarger L).toAF := by
  let m := (L.horiz false).realize
  refine ⟨fun a X => ?_, fun _ _ _ _ _ h => m.exactC h⟩
  let b := algebraMap K0 B.k a
  change m.cT.map (tScalar (L.H.kEnd (L.scalarHom b)) _) = tScalar _ _
  rw [m.cT.map_tScalar, ← TMap.kMap_eq, L.realize_scalarHom, g]
  rfl

omit [B.R.NeutralTensor] in
lemma Glaze.valid : Scalar.Valid (R := B.R) B.scalar where
  add a b := by rw [g,g,g,map_add,map_add]
  mul a b := by rw [g,g,g,mul_comm,map_mul,map_mul]; rfl
  one := by rw [g,map_one,map_one]; rfl

private lemma reflect :
    (chord (enamel B)).Reflects (Scalar.target B.scalar) B.R.nIncl where
  faithful _ := by intros; assumption
  linear a X := by
    change (tScalar (B.R.kEnd (algebraMap K0 B.k a)) (B.R.nObj X)) = tScalar _ _
    rw [g]
  of_short h := B.R.faithful_nObj.of_map_shortExact h

variable [Division] {d : Type} [Fintype d] {D : Set (Width d)} {A : Diagram d B.R.B}

private theorem opaque_lift (h : Scalar.Vertical B.scalar D A) :
    ∃ V, IsPencil (chord (enamel B)) D V ∧ (V.post B.R.nIncl).IsoOn A D := by
  have full : B.R.nIncl.Full := fun _ _ f => ⟨f,rfl⟩
  have pick W : ∃ X, W ∈ D → Nonempty (IsoA (B.R.nIncl X) (A W)) := by
    by_cases q : W ∈ D
    · exact ⟨(h.neutral W q).inN, fun _ => ⟨.refl _⟩⟩
    · exact ⟨0, fun k => (q k).elim⟩
  choose X i using pick
  let e W t := (i W t).some
  classical
  let V : Diagram d B.R.N := ⟨X, fun {W U} f =>
    if t : W ∈ D ∧ U ∈ D then full.preimage ((e W t.1).hom ≫ₐ A.map f ≫ₐ (e U t.2).inv)
    else 0⟩
  have s : (V.post B.R.nIncl).IsoOn A D := by
    refine .mk e (fun W U a b f => ?_)
    simp [Diagram.post, V, a, b, full.map_preimage]
  have a := g.valid.effective
  exact ⟨V, (h.pencil.iso a s.symm).reflect a (reflect g), s⟩

lemma lacquer :
    Cabinet (tint L) (ink (tint L) (enamel B)) B.scalar
      (chord (enamel B)) (enlarger L) where
  valid := ink_valid ..
  valid' := g.valid
  rank A := (L.horiz false).realize.rank_eq _
  degree A := (L.horiz false).realize.deg_eq _
  effective := eff_chord _
  tensor := tensor_chord _
  seat := tint_preserves L
  aim := enlarger_preserves L g
  full h := by
    obtain ⟨V,p,i⟩ := opaque_lift g h
    let e := (L.horiz false).realize.iso
    refine ⟨V,p,.trans ?_ i⟩
    exact .mk (fun W _ => e.app (V W)) (fun _ _ _ _ f => e.natural (V.map f))
  wire X := L.wire_neutral X
  wire' X := (B.R.neutral_ofN X).of_iso ((L.horiz false).realize.ciso X)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
