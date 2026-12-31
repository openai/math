module

public import OAI.NumberTheory.Langlands.Jensen.Stile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.JointAt.OrdinaryOn
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-! # Before Jensen saturation -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
open Jensen

variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes}
    {m : Marking B} {S : Study (Tilt p (Cp p))}

lemma JointAt.stile (j : m.JointAt p) (s : m.SoundAt p) (a : S.Admissible)
    (e : (B.prime p).Eval) : Stile S.region (m p e S) where
  anti o d o' sub := s.anti e ⟨a,o,d⟩ ⟨a,o',sub.trans d⟩ sub
  onOpen o d := j e ⟨a,o,d⟩

variable [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]

lemma SoundAt.ordinary_anti (s : m.SoundAt p) {U V} (u : S.Domain U)
    (v : S.Domain V) (sub : V ⊆ U) : m.ordinary p S U ≤ m.ordinary p S V := by
  rintro A x ⟨t,h⟩
  refine ⟨⟨fun q h => t.tail q (sub h), fun z h => t.small z (sub h)⟩,fun e => ?_⟩
  refine (h e).imp (fun k => s.anti e u v sub A k) fun k => ?_
  exact (k.mono sub).of_le (s.anti e u v sub)

lemma JointAt.ordinary_stile [IsAlgClosed (Tilt p (Cp p))]
    (j : m.JointAt p) (s : m.SoundAt p) (a : S.Admissible) :
    Stile S.region (m.ordinary p S) where
  anti o d o' sub := s.ordinary_anti ⟨a,o,d⟩ ⟨a,o',sub.trans d⟩ sub
  onOpen o d := j.ordinary ⟨a,o,d⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

theorem OAI.NumberTheory.Langlands.Tilt.cp_algClosed_complete (p : Nat.Primes) :
    IsAlgClosed (Tilt p (Cp p)) ∧ CompleteSpace (Tilt p (Cp p)) :=
  ⟨inferInstance,inferInstance⟩
