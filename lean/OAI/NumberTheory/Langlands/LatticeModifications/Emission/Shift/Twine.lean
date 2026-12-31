module

public import OAI.NumberTheory.Langlands.LatticeModifications.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
# Entry through dispatch

If readings at terminal admit earlier prices through a window,
the traversed walk also admits entry, including upon stopping
just after flight.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

open Supply _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {B : T.Patch} {g₀ g F : Face}
  {i : S.Pad U} {j : T.Pad V} {a₀ a : ℝ}

namespace Delivers

variable [Theme.GrowLaw] (l : D.Law)
  (h₀ : k.Delivers p q s B g₀ F i j a₀)
  (h : k.Delivers p q s B g F i j a)
  (e : D.Gate V y q s g₀ g j.data)
include l h₀ h e

theorem middle_gate {n} (b : k.Boarded B i n) :
    D.Gate V y q s g₀ g n := by
  obtain ⟨γ, wall⟩ := h.wall
  exact ⟨e.le, e.slots, (h₀.air b).tgt, (h.air b).tgt,
    (wall.ground.passport l.toBasicLaw (h.fits b wall) wall.fits wall.le).admits e.admits⟩

theorem entry_square [CableKit] :
    CommSq (D.enter U x g₀ g i.data) (D.dispatch k B g₀ F i j)
      (D.dispatch k B g F i j) (D.enter V y g₀ g j.data) := by
  have src : D.Gate U x p s g₀ g i.data :=
    ⟨e.le, e.slots, h₀.src, h.src, (h.passport l).admits e.admits⟩
  have t := h.board
  rw [h.eq l t, h₀.eq l t]
  obtain ⟨γ, wall⟩ := h.wall
  refine (l.air.enter (h₀.air t) (h.air t) src (middle_gate l h₀ h e t)).vert_comp ?_
  exact wall.ground.walk_enter l.toBasicLaw e.le h₀.wall.choose_spec.ground.ne e.slots
    (h.fits t wall) wall.fits wall.le e.admits

end Delivers

namespace Fires

variable {R : Type} {X : UFrame R} {Jd : R → Type} {Y : ∀ r, UFrame (Jd r)}
  {π : (X.bind Y).Reindex V}
  [Lab.BookLaw] (l : D.Law)
  (h₀ : k.Fires p q s B π g₀ F i j a₀)
  (h : k.Fires p q s B π g F i j a)
  (sub : g₀ ⊆ g) (slots : g₀.slots = g.slots)
  (w : Lab.Window X (D.crowd y π g j.data).A (orth g₀) (g₀.route g))
include l h₀ h sub slots w

theorem end_gate :
    D.Gate V y q s g₀ g j.data :=
  ⟨sub, slots, h₀.choir.full, h.choir.full,
    (l.scanRules.passport h.choir).admits
      (w.admits (g₀.safe_route _) (h.choir.stock l))⟩

theorem entry_square [Theme.GrowLaw] [CableKit]
    (admits : ∀ᶠ r in X.f, ((D.crowd y π g j.data).A r).P.Admits (orth g₀) (g₀.route g)) :
    CommSq (D.enter U x g₀ g i.data)
      (D.sendOff k B π g₀ F i j)
      (D.sendOff k B π g F i j)
      ((D.crowd y π g₀ j.data).bup.send (D.crowd y π g j.data).bup id
        (fun r => D.enter (Y r) (y.pull (π.piece r)) g₀ g (j.data.pull (π.piece r)))) := by
  have e := end_gate l h₀ h sub slots w
  refine (Delivers.entry_square l h₀.delivers h.delivers e).vert_comp
    (l.scanRules.enter h.choir.ci h.choir.bij w e ?_)
  filter_upwards [h₀.choir.rows, h.choir.rows, admits] with r a b c
  exact ⟨sub,slots,a,b,c⟩

end Fires
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
