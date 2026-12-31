module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Airing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Hiring

/-!
# Reading stations along a route

Two types of pins; not to be confused:
* edition (reader) on a palette with its stamp;
* total recipe on total palette with its pin.

An ambo is such a station matching these markings, including pose and static
information when the station reads using a fixed packet in another slot.
Here are the main operating criteria.

* Drive: global data shared by all stations of this route.
* Tower: an ambo here satisfying playback; unary guardian meal and credit
  recovery, at any edition roles; fees evolving affinely; tall (enough
  pitches for climbing).
* Seeds: en route supply of licensed flights at the total pin. Early seeds
  additionally amount to usability here as pivots (can place flights before
  this stamp). Need only seed a family of rays.
* Arrayed at total pin: stations cover all poses, using final stamps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- High geometry. Two steps (possibly repeating). -/
def Tall (F : Face) (h : Heading D ι)
    (ray : Qty → ℚ → Prop) (yaw : ℚ → D) :=
  ∀ P : Set (Qty × D), P.Finite → (∀ c ∈ P, F.supports c.1) →
    ∀ z, ∃ u g v k, ray u g ∧ ray v k ∧
      ∀ x b, (x,b) ∈ P → ∀ n m : ℕ, 0 < n → 0 < m →
        let y := x + n • u + m • v
        let d := b + n • yaw g + m • yaw k
        h.live y d ∧ h.cone.Pos (Lab.qr (h.label y d) - z)


namespace Wage
variable (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z) (r : Route M)
variable (ray : Qty → ℚ → Prop) (m : I → Marker)

/-- Route reads here as an operating domain. -/
structure Ride : Prop extends Standing s v w where
  stride {u g} : r.pitch u g → w.Stride u g
  valid {u g n} {φ : Flight M n} : r.Works u g φ → φ.Valid s u

def Seeds :=
  ∀ u g, ray u g → ∀ R, ManyRoles s.U R → ∀ A, RoleSpare s.U A →
    ∃ n, ∃ φ : Flight M n, r.Works u g φ ∧ φ.Free s.U R A ∧
      w.License s v u g φ m

def EarlySeeds (t : Station I) (b : Stamp M) :=
  ∀ u g, ray u g → ∀ R, ManyRoles s.U R → ∀ A, RoleSpare s.U A →
    ∃ n, ∃ φ : Flight M n, r.Works u g φ ∧ φ.Free s.U R A ∧
      w.License s v u g φ m ∧ t.Before φ.all b.text

end Wage

variable (s : Station I) (e : Edict M D ι) (o : Office M D)
  (w : Wage s.U o.lamp Z)
variable (r : Route M) (yaw : ℚ → D)

/-- Operating data. -/
structure Drive : Prop extends Wage.Ride s o.toViewer w r where
  guardian : Guardian e o
  motion {n} (f : Entry I D) (q : Motion M n) :
    o.endorsed e.st e.st.Open e.head f q → e.motion f q
  advance {u g x b} :
    r.pitch u g → e.head.live x b → e.head.live (x+u) (b+yaw g)

  axis {u g n} {φ : Flight M n} :
    r.Works u g φ → φ.Valid e.st u ∧
      o.endorsed e.st e.st.Open e.head (fare I u (yaw g)) φ.q

variable (ray : Qty → ℚ → Prop)

structure Ambo.Tower (j : Ambo M D) : Prop where
  plays : j.Plays e.st s
  sends {R} : Guardian (rerole e R) o → j.Air (rerole e R) o w
  step {u g} : r.pitch u g → ∀ b, j.pay (b+yaw g) = j.pay b + g
  tall : Tall e.st.F (j.face e w) ray yaw

def Arrayed (m : I → Marker) :=
  ∀ x b, w.pose x b →
    ∃ j : Ambo M D, ∃ y d, j.Tower s e o w r yaw ray ∧
      j.pin = m ∧ j.price = 1 ∧ j.stamp.Final e.st ∧
      e.head.live y d ∧ j.watch.width y = x ∧ j.pay d = b

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
