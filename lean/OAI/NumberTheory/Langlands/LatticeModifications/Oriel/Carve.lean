module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI

/-! # High plates and horizontal records with provenance -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

/-- The high-width filter. -/
def upper (F : Face) : Filter Qty :=
  Filter.map F.extend atTop

section
variable {I : Type} {M : Machine I} {p : Lamps M}

def Below (s : Station I) (P Q : Plate p) :=
  ∀ᶠ w in upper s.F, OrdLE s w P Q

def Twin (s : Station I) (P Q : Plate p) :=
  Below s P Q ∧ Below s Q P

end


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
  (c : Seal.Mode) (F : Face) (m : T.Records)

abbrev Paint (x : Years K T) (m : T.Records) := Plate (x.lamp m)

/-- Carved arrow for a plate: it is Wh for some yaw fee in some
backed horizontal torches, with paid high plate this plate. -/
def Carve (w : (x.scene U F m).seed.Obj) (P : Paint x m) {B : (x.venue U c F m).C.Obj}
    (f : B ⟶ ((x.scene U F m).gen c).obj w) :=
  ∃ (t : Narrow x) (a y : ℚ) (z : Seal.Mode),
    t.Backed U F a m b s ∧ Wh t U F a m c z w y f ∧
      (t.duo F a m).hi y = P

variable {U b s c F m} {t : Narrow x} {a : ℚ}

theorem Wh.carve {z w y B} {f : B ⟶ ((x.scene U F m).gen c).obj w}
    (h : Wh t U F a m c z w y f) (v : t.Backed U F a m b s) :
    Carve U b s c F m w ((t.duo F a m).hi y) f :=
  ⟨_,_,_,_,v,h,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
