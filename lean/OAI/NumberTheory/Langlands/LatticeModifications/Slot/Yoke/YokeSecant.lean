module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
import OAI.NumberTheory.Langlands.WireSys.ULSpec

/-!
# Far folded secant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac
open FundamentalCurve WireSys

namespace Yoke

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {i y : J} {X : B.R.N} {L : T.Lock}
variable (h : Yoke i y)

open Filter

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws] [RankQuotients.{0}] [T.SecantLaws]
include h

theorem folded_secant {I : Type} {U : UFrame I} {S : WireSys B.R.N}
    (Q : UL U (fun _ => L.unary) S)
    (r : I → T.Z) (hr : Tendsto (fun n => (r n).1.toAdd) U.f atTop) :
    ∃ e : (L.prod J).Emb S, ∀ {X} (x : (L.prod J).pred X),
      e x = Q.cls fun n => (h.fold L (r n)).sp x := by
  let z n := T.here y (r n)
  have ha : Tendsto (fun n => |(r n).1.toAdd|) U.f atTop :=
    tendsto_atTop_mono (fun _ => le_abs_self _) hr
  have esc : T.Escapes z U.f := by
    intro j k hjk
    rcases h.cover j with rfl | rfl <;>
      rcases h.cover k with rfl | rfl <;> try contradiction
    all_goals simpa [z, h.ne] using ha
  obtain ⟨e,he,-⟩ := L.secant esc Q
  have eq : Q.liftSpec (fun n => h.fold L (r n)) = e.spec := by
    apply L.spec_ext
    intro j X x
    rw [he, Q.liftSpec_sp]
    congr 1
    funext n
    rcases h.cover j with hj | hj
    · simp [hj, h.fold_i, z, h.ne, Tower.Lock.shift]
    simp [hj, h.fold_y, z]
  refine ⟨e, fun x => ?_⟩
  rw [← e.spec_sp, ← eq, Q.liftSpec_sp]

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
