module

public import OAI.NumberTheory.Langlands.LatticeModifications.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Camtensor

/-!
# Joint photography with passive badges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Point
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {W : WireSys B.N} {X Y Z : Lab B.K}

/-- Joint gate camera. -/
def Point.photo (g : Gate (X.prod Y) Z) {ι : Type*} [Fintype ι] (x : ι → B.Post W X) :
    B.Post W Z :=
  B.send W g (B.parcel W (Finset.univ.inf x) ⊤)

variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {m : Mission W o l y}

lemma Mission.Valid.photo (h : m.Valid) (g : Gate (X.prod Y) Z) {ι : Type*} [Fintype ι]
    {x : ι → B.Post W X} (c : m.I → ι → Camera (o.rep.wire X))
    (r : ∀ i, m.Receives (x i) (fun j => (c j i).cut)) :
    m.Receives (Point.photo g x)
      (fun j => ((Camera.joint (c j)).addOn (o.rep.solder g)).cut) := by
  classical
  have t (s : Finset ι) :
      m.Receives (s.inf x) (fun j => s.inf (fun i => (c j i).cut)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.inf_empty]; exact h.top
    | insert i _ _ ih => simp only [Finset.inf_insert]; exact h.inf (r i) ih

  simp_rw [Camera.addOn_cut, Camera.cut, Camera.ker_joint,
    ← o.rep.solder_fiber,KitRep.solder_push]
  exact h.send _ (h.parcel (t _) h.top)
