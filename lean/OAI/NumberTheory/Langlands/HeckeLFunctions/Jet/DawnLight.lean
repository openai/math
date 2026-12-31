module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pitch
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Unary
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Bill
import OAI.NumberTheory.Langlands.StrictTransport
import OAI.NumberTheory.Langlands.ED.Scalar.VHDry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.RankLaws

/-!
# Lights on!
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith FundamentalCurve Tower ED Scope
open scoped Ac

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    [Algebra K0 B.k] {d : ℕ} (s : Pitch L (Stamp d))

omit [Division] [Algebra K0 B.k] in
lemma tint_arr {X Y} (f : (booth L).A X Y) : (tint L).arr f = f :=
  Shift.id_arr f

abbrev Pitch.shot : Shoot (enamel B) (tint L) d where
  X := s.X
  B := s.C
  q := {
    op := ((KEnd.hom (s := L.H.genericScalar L.scalarHom) (X := (L.wire s.X).gen)).toRingHom.comp
      s.f.toRingHom)
    scal a := by
      change KEnd.hom (s.f _) = _
      rw [s.f.commutes,KEnd.hom_algebraMap]
      exact ((tint L).scalar (enamel B) a s.X).symm.trans (tint_arr _)
  }
  p := s.p
  a := ⟨s.A,s.g⟩

lemma shot_action (b : s.C) : s.shot.q.action (tint L) b = KEnd.hom (s.f b) :=
  tint_arr (s.shot.q.op b)

lemma lit [PencilExtension.{0}] [L.H.Coherent] (k : Glaze B)
    (h : s.Rings (-1)) : s.shot.Lit := by
  have e : ink (tint L) (enamel B) = L.hScalar :=
    funext <| L.hScalar_eq fun a => (k a).symm
  have hs : L.hScalar.Valid := e ▸ ink_valid ..
  have a : (ink (tint L) (enamel B)).Horizontal s.shot.a.A := by rw [e]; exact h.horiz
  refine ⟨((booth L).mass _).trans h.mass,h.many,⟨a,h.strict.based,?_⟩,fun b => ?_,_,a,h.rank,
    Upper.above (-1),?_,?_⟩
  · intro U W x
    rw [shot_action]
    exact h.reads x
  · rw [shot_action]
    exact h.rat b
  · change Width.Positive _
    simpa using (Width.positive_one (d := Stamp d))
  · intro W p
    have m := (h.horiz.family hs).no_negative 0 (Set.mem_univ _)
      (Width.Positive.nonneg p) h.pos.le
    have z := le_antisymm m (Bundle.dNeg_nonneg ..)
    erw [Bundle.dNeg,zero_mul,sub_zero,sub_eq_zero] at z
    exact (Bundle.capacity_eq_dPlus (s.A W) 0).trans (by rw [neg_zero]; exact z)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
