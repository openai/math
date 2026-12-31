module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Plan
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

/-!
# Sector bill interface

At a single sector, given the true rows, a valid temperature schedule
(including caps and defect bounds), and a comparison-model insertion
diagram matching the true rows through the required precision (via
normal comparison if paired). Then the mixed column bill is as predicted.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Digit Rates

variable {T : MeterTree}
  {p : ℕ} [Fact p.Prime]
  {V : Type*} [AddCommGroup V] [Module (AinfC p) V]

local notation "Lat" => Submodule (AinfC p) V

/-- Coincidence through temperature w at scale s within upper U.
Same semantics as `Tile.Weakens`. -/
def Match (s w : ℝ) (U X Y : Lat) : Prop :=
  ∀ q : ℚ, 0 ≤ q → (q = 0 ∨ s * (q * logP p) < w) →
    X ⊔ sink q U = Y ⊔ sink q U

variable [Module ℚ V]

/-- Two-row normal comparison (actual inputs Xc Xh, desired
outputs Yc Yh through need n). -/
def Normal (s t n : ℝ) (Uc Uh Xc Xh Yc Yh : Lat) (a : ℚ)
    (index loss : ℝ) : Prop :=
  n + s * loss ≤ t ∧
  ∃ Rc Rh Zc Zh : Lat,
    Match s (t + n) Uc Xc Rc ∧ Match s (t + n) Uh Xh Rh ∧
    Comparator Uc Uh Rc Rh Zc Zh a index loss ∧
    Match s n Uc Zc Yc ∧ Match s n Uh Zh Yh

/-- Attach initial comparison-model lattices Y through level L.
I is the original index. -/
structure Feed (C : T.Coil) (R : Reserve) (D : T.Dial) (b : T.Ticket) (s : ℝ) (L : ℕ)
    (U X : T.Row → Lat) (I : T.Row → ℝ) (Y : T.Row → Lat) : Prop where
  rail (r : T.Row) : Rail (U r) (X r) (I r)
  single (h : T.pair = false) (q : T.Pool) (hq : T.level q ≤ L) :
    Match s (need R q) (U (q, T.left)) (X (q, T.left)) (Y (q, T.left)) ∧
    b.normalDelta q = 0 ∧ b.normalLoss q = 0
  paired (h : T.pair = true) (q : T.Pool) (hq : T.level q ≤ L) :
    let l := (q, T.left)
    let r := (q, T.right h)
    Normal s (D.2 q) (need R q) (U l) (U r) (X l) (X r) (Y l) (Y r)
      (C.normal q) (I r + b.normalDelta q) (b.normalLoss q)

/-- Manufacture insertion moves in comparison model. Z describes lattice
of carrier before each slot or at end. Only paths of length ≤ L used. -/
structure Insert (C : T.Coil) (R : Reserve) (b : T.Ticket) (s : ℝ) (L : ℕ)
    (U : T.Row → Lat) (I : T.Row → ℝ) (Y : T.Row → Lat)
    (Z : T.Lane → T.Path → Fin (T.B+1) → Lat) : Prop where
  root (l : T.Lane) : Z l [] 0 = Y (none, l)
  onward (l : T.Lane) (w : T.Path) (hw : w.length < L) :
    Z l (none :: w) 0 = Z l w (Fin.last T.B)
  move (e : T.Edge) (he : e.path.length < L) :
    Comparator (U e.src) (U e.dst)
      (Z e.lane e.path e.slot.castSucc) (Y e.dst)
      (Z e.lane e.path e.slot.succ) (Z e.lane (some e.slot :: e.path) 0)
      (C.ins e) (I e.dst + b.delta e) (b.loss e)
  small (e : T.Edge) (he : e.path.length < L) : s * b.loss e ≤ R.defect e.path.length

def Ready (C : T.Coil) (D : T.Dial) (b : T.Ticket) (s : ℝ) (L : ℕ)
    (U X : T.Row → Lat) (I : T.Row → ℝ) : Prop :=
  ∃ R Y Z, Fits D R L ∧ Feed C R D b s L U X I Y ∧ Insert C R b s L U I Y Z

/-- Mixed column bill. To be proved via PlayAPI. -/
class Film : Prop where
  fee {p : ℕ} [Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]
    {T : MeterTree} {C : T.Coil} {D : T.Dial} {b : T.Ticket} {s : ℝ} {L : ℕ}
    {U X : T.Row → Submodule (AinfC p) V} {I : T.Row → ℝ}
    (h : Ready C D b s L U X I) (hs : 0 < s) :
    columnFee s U ((columns X).map (rows (AinfC p) (C.top L).mat)) (mask L (temp D)) =
      (∑ r, mask L (temp D) r * I r) + bill D b s L

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
