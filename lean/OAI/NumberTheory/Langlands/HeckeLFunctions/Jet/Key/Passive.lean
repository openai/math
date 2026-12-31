module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tint
public import OAI.NumberTheory.Langlands.ED.Scalar.GenericDefs
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import all OAI.NumberTheory.Langlands.ED.Framed.Constant
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# The constant device
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve ED Scope

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  {k : Type} [Field k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  {X : C} (P : S.Paint R)

namespace Key

variable (q : Key k₀ B S X)

variable [Algebra K0 k]

theorem gen_scal (a) :
    q.action P (algebraMap k B (algebraMap K0 k a)) =
      (ink P k₀).generic.scalar a (P.bundle X).gen := by
  change P.arr (q.op _) = _
  rw [q.scal]
  exact P.scalar ..

namespace Passive

variable {P q} (h : q.Passive P)

omit [Algebra K0 k] in
def lift (b : B) : Mor (P.F X) (P.F X) := (h b).choose

omit [Algebra K0 k] in
theorem gen_lift (b : B) :
    R.gen.map (h.lift b) = q.action P b :=
  (h b).choose_spec

variable [Division] {d : Type} [Fintype d] (p : Framed k d B)

@[implicit_reducible] def device : Device P X d where
  A :=
    { obj := fun _ => P.F X
      map := fun a => h.lift (p.eval a) }
  g := ⟨fun _ => IsoA.refl _⟩

theorem mounts [Division.Laws] (hx : 0 < (P.bundle X).rank) :
    (h.device p).Mounts q p := by
  have inj : Function.Injective (R.gen.map (X := P.F X) (Y := P.F X)) :=
    (P.bundle X).map_injective _
  let r : B →+* Mor (P.F X) (P.F X) := {
    toFun := h.lift
    map_one' := inj (by rw [gen_lift,map_one]; exact (R.gen.map_aid _).symm)
    map_mul' := fun a b => inj (by
      change _ = R.gen.map (_ ≫ₐ _)
      rw [gen_lift,map_mul,AF.map_seq,gen_lift,gen_lift]; rfl)
    map_add' := fun a b => inj (by simp [gen_lift])
    map_zero' := inj (by simp [gen_lift])
  }
  refine ⟨⟨?_, hx⟩, ?_, ?_⟩
  · have hs (a) : r (algebraMap k B (algebraMap K0 k a)) =
        (ink P k₀).target.scalar a (P.F X) := by
      apply inj
      change R.gen.map (h.lift _) = _
      rw [gen_lift, q.gen_scal]
      exact ((ink P k₀).preserves_gen.linear _ _).symm
    exact p.isPencil_constant r (ink_valid P k₀).effective hs IsDomain.univ
  · change edist ((P.bundle X).form.reframe (.refl _)) (P.bundle X).form < ⊤
    simp
  · intro _ _ a
    change aid _ ≫ₐ R.gen.map (h.lift _) ≫ₐ aid _ = _
    rw [gen_lift, Mor.seq_aid, Mor.aid_seq]

end Passive
end Key
end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
