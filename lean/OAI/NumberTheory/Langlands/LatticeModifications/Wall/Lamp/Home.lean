module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI

/-!
# Tools for activating and moving in the chamber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

section

variable (A) (d : Dial S σ)
  (i : R.I) {a l : ℕ} (α : Type) [Finite α]
  {x y : Years S a l}

/-- Extracting the cell arrow from a move. -/
lemma home_tracks {X : A.Cell (x.2.1.layer i α)} {Y : A.Cell (y.2.1.layer i α)}
    (m : (homeCity A d i a l α).Move (a := x) (b := y) X Y) :
    ∃ (e : x ≤ y) (f : X.Arrow Y),
      f.Tracks (x.2.1.down y.2.1 e i α) ∧ f.transplant = m.ref := m.2

def homeStay {X Y : A.Cell (x.2.1.layer i α)}
    (f : X.Arrow Y) (h : f.layer = .refl _) :
    (homeCity A d i a l α).Move (a := x) (b := x) X Y :=
  ⟨f.transplant,le_rfl,f,by
    change f.Tracks (x.2.1.down x.2.1 le_rfl i α)
    rw [Eon.Valid.down_refl]
    exact .of_refl h, rfl⟩

end

variable [Finite σ] {d : Dial S σ} (b : A.Body) (v : d.Valid)
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I} {α : Type} [Finite α]
  {X : A.Cell (h.layer i α)} {x : A.D.Dye α}

include b v in
lemma home_healthy (X : A.Cell (h.layer i α)) :
    ((homePost A d h i α).q X).Healthy :=
  (chamber_valid b v).healthy b (X := X) trivial

lemma home_walk [Subsingleton R.I] [HomeAPI R] {U : A.Rig} {f : X.Arrow U.cell} (t : Turns (h.light i x) f) :
    ∃ l : ((homePost A d h i α).quote X (home_healthy b v X) x).Leg
      ((A.alcove d).quote U (chamber_active b v U)) Eq LinearMap.id,
      l.map = (A.chamber d).token (A.chamber d) LinearMap.id f := by
  let : PlateauAPI R := HomeAPI.plateau
  let : BlinkLaw R := HomeAPI.blink
  obtain ⟨_,l,e⟩ := Edition.walk b (chamber_valid b v) trivial t
  exact ⟨l,e⟩

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
