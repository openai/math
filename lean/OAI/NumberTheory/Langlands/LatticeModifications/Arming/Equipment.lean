module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.LicencePin

/-! Pricing side from age and inertia. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming
set_option autoImplicit false
open DG Pair.Illum Exchange.Borealis Supply

private lemma live (F : Face) : ∃ w a, F.plainHead.live w a := by
  obtain ⟨w, a, s, e⟩ := F.plainHead_valid.surj (fun _ => 1)
  refine ⟨w, a, F.plainHead_valid.live_of_pos s ?_⟩
  rw [PIT.Heading.pos, e]
  intro i
  simp only [Lab.qr_apply, Rat.cast_one, one_pos]

public theorem equipped [Serre.Available.{0}] [Db.Law]
    [CoreLaw] [ZenithLaw] [CastLaw] [CanvasLaw]
    {I : Type} {f : Starlight} {U : UFrame I} {p s d F m}
    (age : (f.years I).Age U p s d F m) (inert : f.W.Inert) :
    Equipped f U F m := by
  have h := CoreLaw.day inert age
  refine ⟨(h .full).spool, ?_, fun x => ((h _).movie x.finder).lively, ?_⟩
  · intro e c
    obtain ⟨b⟩ := (h c).find
    obtain ⟨k⟩ := ((h c).movie b).mount e
    obtain ⟨w, a, l⟩ := live F
    exact ⟨⟨b, k, ⟨⟨w, a, l, trivial⟩, fun _ _ => trivial⟩⟩⟩
  · intro e c wide x z eq hz
    subst c
    have j := (age.pin .full).complete hz
    exact ⟨j.direct trivial, j.inverse trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
