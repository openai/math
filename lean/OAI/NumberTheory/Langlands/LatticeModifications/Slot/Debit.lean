module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.FleetScreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.FilmDiary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Joint blade screen on a mixing deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands ArithmeticIntersections

open ArithmeticShtukas Cyc Jensen BLine

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  [TensorMeasured (FG C)]
  {N : Ac.{0}} [Tensor N] {S : WireSys N} {F : TFun N (FB C)}

lemma diary_admits {f : Fleet R p} {q : Vocalist R p C}
    (mem : f.Member q)
    {M : Mixer p C} (bill : q.vocal.Playbill q.choir M)
    {a : Film p S F} (ref : ∀ {U g}, M.watch U g → a.Refrain U g) :
    (roster (fleetScreen f)).admits q.vox (diary a) := by
  refine ⟨q.fused,?_⟩
  intro target w δ k H
  obtain ⟨b,bp,i⟩ := H.banded
  obtain ⟨T,st,u,adm,sub,reg,g,le,w,_⟩ := bill H.openSet H.isOpen
    (i.trans (band_subset bp.le))
  refine ⟨_,adm,sub,reg,?_⟩
  rintro _ _ ⟨x⟩
  refine ⟨mem.has,q,rfl,mem.toValid,?_⟩
  intro _ _ _ harm bound
  refine ⟨T,st,rfl,u,?_⟩
  intro h
  obtain ⟨_,lo⟩ := bound
  unfold Reel.Theater.Pos
  rw [u]
  exact ((ref w Set.Subset.rfl H.isOpen
    ⟨harm,fun z hz => (lo z hz).1.le⟩ x h).of_le le).signed _

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
