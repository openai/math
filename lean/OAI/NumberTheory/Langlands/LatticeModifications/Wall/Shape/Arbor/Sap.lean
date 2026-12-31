module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Socket.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shade

/-!
# Multi-wire lattices with sap

Common size assumptions: exponent large, width covers even arbitrary coats.
Margin and arrow identity in fibers of the canopy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
open AG Cable _root_.CategoryTheory canopy

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
  {n D : ℕ} {E : Type} {σ : Equiv.Perm E}

/-- A bounded tethered cable with large exponent. The permutation
is left as an argument only for convenience; it should be trivial. -/
structure Sap (F : G.Map (S.gd l) f) (n : ℕ) (E : Type) where
  D : ℕ
  σ : Equiv.Perm E
  fix (e) : σ e = e
  z : Cable R.p (canopyGd F) n E σ D
  b : ℕ
  w : ℕ
  large : 2*b+1 < R.p^D
  room : w+4 ≤ b
  level : 2*w+2 ≤ l
  bound {A : CommAlgCat.{0} R.k} [PerfectRing A R.p] (x y : canopy f A) :
    (down f).app x = (down f).app y → Gauge.Tether l w (z.T x) (z.T y)

namespace Sap

variable (s : Sap F n E)

def action (e : E) := s.z.action e (s.fix e)
abbrev std (e : E) := s.z.socket.std e

variable {e : E} {L : (s.z.socket.system e).Lat}

include s in
lemma lvl : 1 ≤ (l : ℕ∞) := by
  exact_mod_cast (show 1 ≤ l by have := s.level; omega)

lemma margin (h : Socket.Coat (down f) L) :
    (s.action e).Margin L s.b := by
  refine ⟨by have := s.room; omega, ?_⟩
  intro A _ x
  exact Insulation.margin (e := e) (h.thin x) rfl (s.bound x x rfl).left s.room

lemma arrow (h : Socket.Coat (down f) L) {A : CommAlgCat.{0} R.k} [PerfectRing A R.p]
    (x y : canopy f A) (eq : (down f).app x = (down f).app y) :
    ((s.action e).pair L x).Arrow ((s.action e).pair L y) 1 :=
  Insulation.arrow (e := e) (s.bound x y eq) (by exact_mod_cast s.level) rfl rfl
    (h.thin x) (h.eq y x eq.symm)

lemma back_std (e : E) : (s.action e).back (s.std e) = s.z.pass.rel e := by
  apply GhostSystem.Lat.ext
  intro A _ x
  change Lat.gauge _ ((Lat.std ..).map _) = _
  rw [Lat.map_std]
  rfl

lemma coat (e : E) : Socket.Coat (down f) (s.std e) := Socket.coat_std ..

variable {Y : Space R.k} {H : GD Y} {g : Y ⟶ X}

def pull (J : H.Map G g) : Sap (J.trans F) n E where
  D := s.D
  σ := s.σ
  fix := s.fix
  z := s.z.pull (changeMap F J)
  b := s.b
  w := s.w
  large := s.large
  room := s.room
  level := s.level
  bound _ _ eq := s.bound _ _ (congrArg g.app eq)

end Sap
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
