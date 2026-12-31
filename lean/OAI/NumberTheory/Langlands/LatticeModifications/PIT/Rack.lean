module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frame

/-!
# Deterministic rack from a capsule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Stamping
open scoped Ac

/-- Coupon panel. Multiple modes permit bundling many spigots
on one pedestal to be selectively used in different masks. -/
structure Panel {N : Ac.{0}} [Tensor N] (r : Graded N Grade) (J β : Type) where
  word : J → Tokens
  spark (j) : β → r.Mover (word j)

variable {J β : Type}

namespace Panel

section

variable {N : Ac.{0}} [Tensor N]

def body (C : J × β → N) : List (J × β) → N
  | [] => tUnit N
  | a :: xs => body C xs ⊗ₒ C a

variable {r : Graded N Grade} (P : Panel r J β)

abbrev coupon (a : J × β) := P.spark a.1 a.2

abbrev ped := body fun a => (P.coupon a).carrier

def lit (d : β) (w : Finset J) (a : J × β) : Bool := by
  classical
  exact decide (a.1 ∈ w ∧ a.2 = d)

/-- Leftover selections of a tail of the panel. -/
def keys (xs : List (J × β)) (d : β) (w : Finset J) : Finset J := by
  classical
  exact w.filter fun j => (j,d) ∈ xs

abbrev bag (w : Finset J) := w.biUnion P.word


/-- Operation to the named output word, intended to be
`P.bag (keys xs d w)` (bag of all selected keys of installed
coupons). -/
def drive (d : β) (w : Finset J) :
    (xs : List (J × β)) → (A : Tokens) →
    Mor (P.ped xs) (r.v (deg A) ⊗ₒ P.ped xs)
  | [], A => if h : A = ∅ then h ▸ still r (tUnit N) else 0
  | a :: xs, A =>
    wrap (drive d w xs (P.bag (keys xs d w))) (arrow (P.coupon a) (lit d w a)) A

abbrev all (J β : Type) [Finite J] [Finite β] : List (J × β) :=
  letI := Fintype.ofFinite (J × β)
  Finset.univ.toList

def steer [Finite J] [Finite β] (d : β) (w : Finset J) :
    Mor (P.ped (all J β)) (r.v (deg (P.bag w)) ⊗ₒ P.ped (all J β)) :=
  P.drive d w _ _

end

variable [Finite J] [Finite β]

def grab {B : Bench} {r : Graded B.N Grade} (P : Panel r J β) (d : β) (w : Finset J) :
    Car r B.A (deg (P.bag w)) (P.ped (all J β)) (P.ped (all J β)) :=
  Car.mk (B.F.map (P.steer d w ≫ₐ (tBraid ..).hom))

variable {I : Type} {M : Machine I} {i : I}

def rack (P : Panel (M.R i) J β) (d : M.Mask i → β) : Rack M i J where
  ped := P.ped (all J β)
  word := P.word
  grab j := P.grab (d j)

end Panel

namespace Capsule
variable {N : Ac.{0}} [Tensor N] {r : Graded N Grade} {n : ℕ}

def panel (c : Capsule r n β) : Panel r (Keys (n+1) c.k) β :=
  ⟨c.word, c.spark⟩

/-- Grid frame (one year, one mask). -/
def frame {B : Bench} {r : Graded B.N Grade} [Finite β] (c : Capsule r n β) (d : β) :
    Grid.Frame r n where
  k := c.k
  rack := ⟨_, c.word, c.panel.grab d⟩
  anchor := c.anchor
  aux := c.aux

end Capsule

namespace Forge.Box
variable {I : Type} {M : Machine I} {p : Forge M}

def grid (x : p.Box) : Grid M p.n where
  k := x.k
  rack i := (x i).panel.rack (p.net.select i)
  anchor i := (x i).anchor
  aux i := (x i).aux

theorem frame (x : p.Box) (i j) : x.grid.frame i j = (x i).frame (p.net.select i j) :=
  rfl

end Forge.Box
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
