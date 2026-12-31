module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Maker

/-!
# Preparing nominal entry
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo DG _root_.CategoryTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S}

namespace Vista

variable {r : Wall.Reservoir} {D : Daylight S}
  {I : Type} {U : UFrame I} {H : Station W U}

omit [VelocityKit.{0}] [Db.Law] in
lemma sub {B : Face} (s : B = H.F ∨ B = H.G) :
    B ⊆ H.θ.pair.face := by
  rcases s with rfl | rfl
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left

omit [VelocityKit.{0}] [Db.Law] in
lemma nonempty {B : Face} (s : B = H.F ∨ B = H.G) : B.Nonempty := by
  rcases s with rfl | rfl
  · exact H.nonemptyX
  · exact H.nonemptyY

lemma pair_age (vase : Vase W r D) {C} (h : H.Serves D r C)
    {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
    (H.star.years I).Age U (H.P.seat.dials I)
      (fun _ => S.clock.totalDim) {H.i.card} A H.recd ∧
    (H.star.years I).Age U (H.P.seat.dials I)
      (fun _ => S.clock.totalDim) {H.i.card} B H.recd := by
  have n := nonempty s
  have m : A.slots.Nonempty := by rw [t.slots]; simpa [Face.slots] using n
  have e := vase.incidence h
  exact ⟨e.age (by simpa [Face.slots] using m) (t.sub.trans (sub s)), e.age n (sub s)⟩

open Wall Filigree

variable [HaveLocale] [W.Installed] [Payroll W]
    {cn : Census}

omit [Db.Law]

lemma brief (p : Prize W r cn D)
    (h : H.Site D r) {B : Face} (s : B = H.F ∨ B = H.G) :
    ∃ (d : Diadem H.g) (k : Crown d) (j : ℕ),
      H.p.Brief (beta H.g) B j k cn := by
  obtain ⟨d, k, top⟩ := p.top h
  rcases s with rfl | rfl
  · exact ⟨_, _, _, top⟩
  · exact ⟨_, _, _, h.briefY top⟩

lemma earns (p : Prize W r cn D) (b : Bias W cn)
    (h : H.Site D r) (c : Seal.Mode)
    {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
    H.p.Oriented (H.petalVenue c A) (H.petalVenue c B) (H.petalEntry c A B) ∧
      H.petalEntry c B B = 𝟙 _ := by
  obtain ⟨_, _, _, _, far⟩ := exists_branch U
  obtain ⟨_, _, _, f⟩ := brief p h s
  have fit := h.fits (sub s)
  exact ⟨(b.cut f t).rank c far fit, b.rank_id f c far fit⟩

end Vista
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
