module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Petal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue

/-!
# Bare stalls
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide Stereo Filter

open DG Pair Pair.Illum Exchange.Borealis

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section
variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {S : Stall f U Z} {F G : Face}

/-- See also `Medallion.exists_bare`. -/
private lemma bare {σ : Bay F} {m c s}
    (d : Daytime f U F m c s) (sound : σ.Sound) {w} (hw : σ.Wide w)
    (e : Spool f U) : Nonempty (Bare e F m c σ.Wide) := by
  obtain ⟨a⟩ := d.find
  obtain ⟨b⟩ := (d.movie a).mount e
  refine ⟨⟨a,b,⟨w,0,hw.1,hw⟩,?_⟩⟩
  intro _ _ _ _ h g
  exact bay_add sound h.sel g.supports g.nonneg

omit [GeneralizedBooleanAlgebra Z] in
public theorem Stall.exists_bare [CoreLaw] (inert : f.W.Inert) (sound : S.σ.Sound)
    (ready : Ready U S.p S.s S.t S.m) (e) :
    Nonempty (S.left S.t.fx e) ∧ Nonempty (S.right S.t.fy e) := by
  obtain ⟨_,w⟩ := sound.exists_wide
  constructor
  · exact bare (CoreLaw.day inert ready.l.age.choose_spec _) (full_left sound).sound
      ((strait_avenue sound).project w) _
  · exact bare (CoreLaw.day inert ready.r.age.choose_spec _) (full_right sound).sound
      ((strait_avenue sound).symm.project w) _

end

end OAI.NumberTheory.Langlands.LatticeModifications.Single
