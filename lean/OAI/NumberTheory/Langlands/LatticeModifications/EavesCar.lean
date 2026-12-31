module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail
import OAI.NumberTheory.Langlands.DG.TwNatural

/-! # Functorial overlap of testers -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Licence

variable {ι : Type}

/-- Minimal input. In particular need to send a source relation
to zero in the stable target tester, not necessarily to
a designated relation. -/
structure GoodCar (S T : Test ι) (f : S.Packet ⥤ T.Packet) : Prop where
  add : f.Additive
  rank x : T.rank (f.obj x) = S.rank x
  label x : T.label (f.obj x) = S.label x
  rel : letI := add; ∀ ⦃x⦄, S.rel x → T.null ((DG.cpx.map f).obj x)

namespace GoodCar

variable {S T : Test ι} {f : S.Packet ⥤ T.Packet}
variable (h : GoodCar S T f)
variable [RoofLaw]
include h

theorem enhances : letI := h.add; ∃ F : Enh S.T T.T, F.comp S.q = T.q.comp (cpx.map f).enh := by
  let := h.add
  apply S.Tw.quotient_desc
  intro x r
  exact T.null_iff.mp (h.rel r)

def rail : Rail S T where
  f := f
  add := h.add
  rank := h.rank
  label := h.label
  F := h.enhances.choose
  comm := h.enhances.choose_spec

theorem null : letI := h.add; ∀ ⦃x⦄, S.null x → T.null ((cpx.map f).obj x) :=
  fun {_} => h.rail.null

end GoodCar

def Licence.Rail.id (S : Test ι) : Rail S S where
  f := 𝟭 _
  rank _ := rfl
  label _ := rfl
  F := S.T.eta
  comm := by
    rw [DGCat.Obj.eta_comp, cpx.map_id, Strict.id_enh, DGCat.Obj.comp_eta]

end OAI.NumberTheory.Langlands.LatticeModifications
