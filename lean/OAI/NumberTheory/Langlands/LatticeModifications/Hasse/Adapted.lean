module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard

/-!
# Residual frames adapted to stable flags

On a stable jump, transport to the permuted jump is by expanding a
class in two ways: by the given representative mod the lower state,
and as a lifted class mod the lower lifted state, in the appropriate
rail. After a multiple of the permutation order we obtain a Frobenius
operator on the jump.

Require basis columns adapted to the flag to be fixed on the jumps for
this operator. This gives a unipotent-by-finite reduction; possibly
larger finite group than by requiring transported bases adjacent
around each cycle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
  {A : Type} [CommRing A]

namespace Sig

variable (s : Sig b n)

/-- Block intervals. -/
def In (a : s.Jump) (i : Fin n) : Prop :=
  s.rank a.lo ≤ i.val ∧ i.val < s.rank a.hi

def turns := (Fintype.card s.Jump).factorial

lemma turns_pos : 0 < s.turns := Nat.factorial_pos _

/-- Preserve blocks from the top, upper triangular between blocks. -/
def Upper (f : MatUnit n A) : Prop :=
  ∀ (x : s.State) (i j : Fin n), j.val < s.rank x → s.rank x ≤ i.val →
    f.val i j = 0

def FiniteDiag (q : ℕ) (f : MatUnit n A) : Prop :=
  ∀ (a : s.Jump) (i j : Fin n), s.In a i → s.In a j →
    f.val i j ^ q = f.val i j

def Roof (p D : ℕ) (f : MatUnit n A) : Prop :=
  s.Upper f ∧ s.FiniteDiag (p ^ (D * s.turns)) f

end Sig

namespace Pair

variable [ZeroCast A p] [PerfectRing A p]
  {x : Pair p D n A} {s : Sig b n}

def liftMove (x : Pair p D n A) (j : Fin (2*b)) :
    Lat.Move p n (pfrobPow A p (-(D:ℤ))) :=
  ((Lat.Move.base p n _).adjust (MatUnit.aut x.T)).adjust
    (Lat.scale ((j.val:ℤ)-b))

namespace Graph

variable (g : x.Graph s) (h : s.Stable)

/-- Carry a column around one jump. -/
def Link (a : s.Jump) (v w : Lat.Vec p n A) : Prop :=
  v ∈ (g.R a.hi).sub ∧
  w ∈ (g.R (h.perm a).hi).sub ∧
  ∃ z, z - v ∈ (g.R a.lo).sub ∧
    z - (x.liftMove (h.helper a)).linear w ∈
      (x.lift (h.helper a) (g.R (h.perm a).lo)).sub

def Tour : ℕ → s.Jump → Lat.Vec p n A → Lat.Vec p n A → Prop
  | 0, a, v, w => v ∈ (g.R a.hi).sub ∧ w - v ∈ (g.R a.lo).sub
  | t+1, a, v, w => ∃ y, g.Link h a v y ∧ Tour t (h.perm a) y w

end Graph

/-- Pair in cursor coordinates. -/
def std (D : ℕ) (T : MatUnit n (Ghost p A)) : Pair p D n A :=
  ⟨Lat.std p n A, T⟩

variable (p) in
def column (f : MatUnit n A) (i : Fin n) : Lat.Vec p n A :=
  (Lat.stdEquiv p n A (fun j => WittVector.teichmuller p (f.val j i))).val

/-- All full graphs satisfy the column test. -/
def Pass (D : ℕ) (s : Sig b n) (T : MatUnit n (Ghost p A))
    (f : MatUnit n A) : Prop :=
  ∀ (g : (std D T).Graph s), g.Full →
    ∀ (h : s.Stable) (a : s.Jump) (i), s.In a i →
      g.Tour h s.turns a (column p f i) (column p f i)

/-- Adaptation, tested on perfect fields. -/
def Adapted (D : ℕ) (s : Sig b n) (T : MatUnit n (Ghost p A))
    (f : MatUnit n A) : Prop :=
  ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
    Pass D s (MatUnit.map (Ghost.map φ) T) (MatUnit.map φ f)

end Pair
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
