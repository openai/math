module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb
public import OAI.NumberTheory.Langlands.Performance

/-!
# Flashing on stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Bulb
open scoped Ac

variable {A : Ac.{0}} [Tensor A] {sat : A} {X : Dial} (p : Bulb sat)
    (S : Performance X.C A)

theorem lead :
    ∃ a : S.actor p.lamp ⟶ (S.actor p.dress).comp (S.actor sat),
      ∀ v : X.C.triCat.ac,
        atV a v = (S.action.map (aid v) p.eta ≫ₐ (S.action.assoc v sat p.dress).inv : Mor _ _) := by
  obtain ⟨a,e⟩ := (S.perform.arrow p.eta).seq (S.perform.assoc sat p.dress).inv
  refine ⟨a, fun v => ?_⟩
  have eq : S.action.map (aid v) p.eta = (S.data.map p.eta).app v :=
    Orch.action_aid_left _ _ _
  rw [eq]
  exact congrArg (·.app v) e

variable {U : Enh X.C X.C} (run : S.actor sat ⟶ U)

/-- Define a flash from a bulb (with a choice of enhancement of the eta leg). -/
def flash : Flash X where
  T := S.actor sat
  U := U
  run := run
  lamp := S.actor p.lamp
  dress := S.actor p.dress
  lead := (lead p S).choose

theorem beam_flash {v w : X.C.triCat.ac} (i : Mor v w) :
    X.C.triCat.packMor ((S.actor p.lamp).h.map i ≫ (p.flash S run).ray w) =
    p.beam S.action i (X.C.triCat.packMor (atV run w)) := by
  let g := X.C.triCat.packMor (atV run w)
  let b := atV (p.flash S run).lead w

  change (acFunctor (S.actor p.lamp).h).map i ≫ₐ
    (X.C.triCat.packMor b) ≫ₐ (acFunctor (S.actor p.dress).h).map g = _
  have e : X.C.triCat.packMor b =
      S.action.map (aid w) p.eta ≫ₐ (S.action.assoc w sat p.dress).inv :=
    (lead p S).choose_spec w
  erw [← S.actor_map, ← S.actor_map, e]
  erw [Mor.seq_assoc (S.action.map (aid w) _), ← Mor.seq_assoc,
    ← BiAF.map_seq, Mor.seq_aid, Mor.aid_seq]
  rfl

variable {d : ℕ} {s : Sonar d X} {W : Ac.{0}} [Abel W] [Measured W]

abbrev receipt (H : AF s.C.triCat.ac W) (x : ℚ) : AF X.C.triCat.ac W :=
  (acFunctor (s.listenAt x)).seq H

/-- Lit from a sill-shortened home and a test on the full operation after reading. -/
lemma lit {H : AF s.C.triCat.ac W} {x : ℚ} {ε : ℝ}
    {v w : X.C.triCat.ac} {T : ActionA W A}
    (M : S.action.ModData T (receipt H x))
    (i : Mor v w) (short : Sill (C := X.C.triCat) v w)
    (pure₁ : s.base.P.Icc 0 0 ((s.listenAt x).obj ((S.actor p.lamp).ob w)))
    (pure₂ : s.base.P.Icc 0 0 ((s.listenAt x).obj ((S.actor p.dress).ob (U.ob w))))
    (slit : Sight (ε/2) (p.beam T ((receipt H x).map i)
      ((M.move w sat).hom ≫ₐ (receipt H x).map (X.C.triCat.packMor (atV run w))))) :
    (p.flash S run).Lit s H ε v x := by
  refine ⟨w,i,short,pure₁,pure₂,?_⟩
  change Sight (ε/2) ((receipt H x).map (X.C.triCat.packMor
    ((S.actor p.lamp).h.map i ≫ (p.flash S run).ray w)))
  have e := congrArg (receipt H x).map (p.beam_flash S run i)
  rw [e]
  exact slit.iso (M.move v _) (M.move (X.C.triCat.pack (U.ob w)) _)
    (p.bill M i (X.C.triCat.packMor (atV run w)))

end Bulb
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
