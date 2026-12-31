module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Homecoming
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Accounts
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant

/-! # Reconciling seals -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {m : Seal.Mode} {e : P.Extension}


variable (g : P.H.Coherent)

include g in
theorem legal {i j} (a : P.bill.seeds.edge i j) :
    P.H.Legal (P.bill.grove.shoot _ a) := by
  cases a with
  | horizontal a _ => exact a.legal
  | vertical _ _ => exact Hedge.legal_id g _

variable [CanvasLaw] {b}
  (v : P.bill.studio.Valid P.F.cone b)
  (w : P.Family m) (s : P.Sibling m e)
  (h : e.Certified)

include g v w h

theorem covers_atom {i j} (a : P.bill.seeds.edge (P.key i) (P.key j)) :
    ∃ f : P.Edge i j, s.arrow f = (P.A.gen m).map a := by
  let u : P.Old i j := ⟨_,legal g a⟩
  obtain ⟨f,r⟩ := h.enlarge u
  refine ⟨f,(w.old s h.toAccounted u f r).trans ?_⟩
  obtain ⟨_,d⟩ := v.scan m
  exact d.eq ((d.live _).mp ((d.live _).mono fun _ y x =>
    ⟨_,d.stroke (P.horizon u) x y,d.stroke a x y⟩))

theorem covers : Covers s.seeds (P.A.gen m) := by
  have surj (x : P.bill.seeds.Obj) : ∃ i, P.key i = x := by
    rcases x with ⟨i,t⟩
    obtain rfl : (0 : Idle) = t := Subsingleton.elim _ _
    exact ⟨i,rfl⟩
  have k (x : P.bill.seeds.Obj) : P.key x.1 = x := by
    obtain ⟨_,rfl⟩ := surj x; rfl

  refine ⟨Prod.fst,fun x => eqToIso (congrArg _ (k x)),fun i => ⟨P.key i,rfl⟩,?_⟩
  intro x y a
  obtain ⟨i,rfl⟩ := surj x; obtain ⟨j,rfl⟩ := surj y
  obtain ⟨f,r⟩ := covers_atom g v w s h a
  right
  refine ⟨f,?_⟩
  change s.arrow f ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id,Category.id_comp,r]

/-- Equivalence in any mode with authentic economical-bonus seal. -/
theorem per_mode {Y : Mint P.heart} (y : Y.Good 1) :
    ∃ z : P.bill.test.Feasible Y.metal.C, (e.scene Y z).Ready ∧
      ∃ i : ((e.scene Y z).sec m).C ≅ (P.A.sec m).C,
        (e.scene Y z).At m (P.A.sec m).P.price s.seeds 1 i.hom := by
  have d := v.priced y
  have r : (e.scene Y d.feasible).Ready := fun _ z => d.complete z
  have u := v.look m y
  obtain ⟨i,a,_⟩ := enlarged w.ready r w.tiny u.runs (covers g v w s h)
    (extendTreaty ((v.look .direct y).gen.some ≪≫ u.gen.some.symm) h.toAccounted s).symm
  exact ⟨_,r,i,a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
