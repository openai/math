module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rail
public import OAI.NumberTheory.Langlands.Probe.Line

/-!
# The projective pencil: deterministic packets and raw matrices

For `windows:grid` in Paper 4, with subsequent synchronizations. This file gives
definitions at the low level, including all fallbacks for small years. On a rail
of dimension `n+1` a grid constructs a realization of lines and monomials;
an atlas uses a family of grids to realize the many-direction construction.
Its exact behavior in one year (even one mask) is specified.

Unlike the fixed window in the manuscript, ours is a rectangular box which **grows**
in each free coordinate proportionally to the level. Thus positive translations
don't exit, and the Koszul vanishing can be certified using inclusions from the
whole initial vertex.

The proofs of the construction and its properties follow separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Probe
open scoped Ac

/-- Data giving rise to a many-direction projective pencil. -/
structure Atlas {I : Type} (M : Machine I) {σ : Type} (d : σ → ℕ) where
  origin : Batch M.N
  axis (a : σ) : Grid M (d a)

variable {I : Type} {M : Machine I} {i : I} {n : ℕ}
variable {σ : Type} {d : σ → ℕ}
variable {B : Bench}

/-- One-year, one-mask data of a rack. -/
structure Rack.Frame (R : Graded B.N Grade) (J : Type) where
  ped : B.N
  word : J → Tokens
  grab (w : Finset J) : Car R B.A (deg (w.biUnion word)) ped ped

/-- One-year, one-mask data of a grid. -/
structure Grid.Frame (R : Graded B.N Grade) (n : ℕ) where
  k : ℕ
  rack : Rack.Frame R (Keys (n+1) k)
  anchor : Tokens
  aux : B.N

/-- One-year, one-mask data of an atlas. -/
structure Atlas.Frame (R : Graded B.N Grade) (d : σ → ℕ) where
  origin : Pkt B.N Grade
  axis (a : σ) : Grid.Frame R (d a)

attribute [ext] Rack.Frame Grid.Frame Atlas.Frame

@[instance_reducible]
def Rack.frame {J : Type} (r : Rack M i J) (j : M.Mask i) :
    Rack.Frame (M.R i) J :=
  ⟨r.ped, r.word, r.grab j⟩

@[instance_reducible]
def Grid.frame (g : Grid M n) (i : I) (j : M.Mask i) : Grid.Frame (M.R i) n :=
  ⟨g.k i, (g.rack i).frame j, g.anchor i, g.aux i⟩

@[instance_reducible]
def Atlas.frame (A : Atlas M d) (i : I) (j : M.Mask i) : Atlas.Frame (M.R i) d :=
  ⟨A.origin i, fun a => (A.axis a).frame i j⟩

variable {R : Graded B.N Grade}

namespace Rack.Frame

variable {J : Type} (F : Frame R J)

@[instance_reducible]
def pos (w : Finset J) : Atom B.N Grade := ⟨deg (w.biUnion F.word), F.ped⟩

def take (w : Finset J) (d : Grade) : Car R B.A d F.ped F.ped := by
  classical
  exact if h : deg (w.biUnion F.word) = d then (F.grab w).regrade h else 0

def walk [DecidableEq J] (w v : Finset J) : Ent R B.A (F.pos w) (F.pos v) :=
  F.take (v \ w) _

end Rack.Frame

namespace Grid

/- Growing box geometry with `n` free coordinates; `0` is the compensator. -/
namespace Box

open CategoryTheory.Langlands

variable (n k : ℕ) (t : ℚ)

def width (n k : ℕ) (t : ℚ) := ⌊(side n k : ℚ) + t * k.factorial⌋₊

def total (k : ℕ) (t : ℚ) := ⌊(center k : ℚ) + t * k.factorial⌋₊

def idx (n k : ℕ) (t : ℚ) : Fidx := .fin (Fintype.card (Fin n → Fin (width n k t)))

def chart : (idx n k t).el ≃ (Fin n → Fin (width n k t)) :=
  (Fintype.equivFin _).symm

def point (u : idx n k t) : Fin (n+1) → ℕ :=
  let y := fun i => (chart n k t u i).val
  Fin.cons (total k t - ∑ i, y i) y

def keys (u : idx n k t) : Finset (Keys (n+1) k) :=
  Finset.univ.filter fun j => (j.2 : ℕ) < point n k t u j.1

def Shifts {t s : ℚ} (v : Fin (n+1) → ℚ) (u : idx n k t) (w : idx n k s) : Prop :=
  ∀ j, point n k t u j + count k (v j) = point n k s w j

end Box

@[instance_reducible]
def box (g : Grid M n) (t : ℚ) : Batch M.N :=
  fun i => ⟨Box.idx n (g.k i) t, fun u =>
    (Atom.mk (deg (g.anchor i)) (g.aux i)).mul
      ((g.rack i).pos (Box.keys n _ t u))⟩

namespace Frame

variable (F : Frame R n)

@[instance_reducible]
def peg : Atom B.N Grade := ⟨deg F.anchor, F.aux⟩

@[instance_reducible]
def pkt (t : ℚ) : Pkt B.N Grade :=
  ⟨Box.idx n F.k t, fun u => F.peg.mul (F.rack.pos (Box.keys n _ t u))⟩

def path (t s : ℚ) (v : Fin (n+1) → ℚ) : Mat R B.A (F.pkt t) (F.pkt s) := by
  classical
  exact fun u w => if Box.Shifts _ _ v u w then
    (F.rack.walk (Box.keys n _ t u) (Box.keys n _ s w)).wl F.peg else 0

end Frame

/-- Raw matrix of a monomial in one direction, including small-year fallback. -/
def path (g : Grid M n) (t s : ℚ) (v : Fin (n+1) → ℚ) : MX M (g.box t) (g.box s) :=
  fun i j => (g.frame i j).path t s v

end Grid

namespace Atlas

open _root_.CategoryTheory

/-- Fixed order, the same across all years and atlases. -/
def order (σ : Type) [Finite σ] : List σ :=
  letI := Fintype.ofFinite σ
  Finset.univ.toList

/-- Packets from selected directions (anchor first, list read tail first). -/
@[instance_reducible]
def weave {N : Ac.{0}} [Tensor N] (a : Pkt N Grade) (p : σ → Pkt N Grade)
    (l : List σ) : Pkt N Grade :=
  l.foldr (fun i x => x.mul (p i)) a

def boxList (A : Atlas M d) (l : List σ) (x : σ → ℚ) : Batch M.N :=
  fun i => weave (A.origin i) (fun a => (A.axis a).box (x a) i) l

namespace Frame

variable (F : Frame R d)

@[instance_reducible]
def pktList (l : List σ) (x : σ → ℚ) : Pkt B.N Grade :=
  weave F.origin (fun a => (F.axis a).pkt (x a)) l

variable {x y : σ → ℚ}

/-- Monomial motion. -/
def crossList (m : Monom d x y) (l : List σ) :
    Mat R B.A (F.pktList l x) (F.pktList l y) :=
  match l with
  | [] => Mat.id R B.A F.origin
  | a :: tail =>
    let g := (F.axis a).path (x a) (y a) (m.pow a)
    ((crossList m tail).wr ((F.axis a).pkt (x a))).seq (g.wl (F.pktList tail y))

variable [Finite σ]

def pkt (x : σ → ℚ) : Pkt B.N Grade := F.pktList (order σ) x

def cross (m : Monom d x y) : Mat R B.A (F.pkt x) (F.pkt y) :=
  F.crossList m (order σ)

def arrow : (bundle d x ⟶ bundle d y) →ₗ[ℚ] Mat R B.A (F.pkt x) (F.pkt y) :=
  (Finsupp.linearCombination ℚ F.cross).comp Line.coeff.toLinearMap

@[simp]
lemma arrow_edge (m : Monom d x y) : F.arrow m.edge = F.cross m := by
  simp [arrow]

end Frame

variable (A : Atlas M d) {x y : σ → ℚ}

def crossList (m : Monom d x y) (l : List σ) : MX M (A.boxList l x) (A.boxList l y) :=
  fun i j => (A.frame i j).crossList m l

variable [Finite σ]

def box (x : σ → ℚ) : Batch M.N := A.boxList (order σ) x

def cross (m : Monom d x y) : MX M (A.box x) (A.box y) :=
  A.crossList m (order σ)

/-- Raw matrix of a line arrow. -/
def arrow : (bundle d x ⟶ bundle d y) →ₗ[ℚ] MX M (A.box x) (A.box y) where
  toFun f i j := (A.frame i j).arrow f
  map_add' f g := funext fun i => funext fun j => map_add (A.frame i j).arrow f g
  map_smul' c f := funext fun i => funext fun j => map_smul (A.frame i j).arrow c f

@[simp]
lemma arrow_edge (m : Monom d x y) : A.arrow m.edge = A.cross m :=
  funext fun i => funext fun j => (A.frame i j).arrow_edge m

end Atlas
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
