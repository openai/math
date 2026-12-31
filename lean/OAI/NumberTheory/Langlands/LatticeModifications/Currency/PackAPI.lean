module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint.Houses
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

/-!
# Validity on batching

Provides stamps (`Stamp.Fits.good`: good booth from an eligible stamped panel),
packing of mints and ledgers, criteria for coverage (`Rooms.covers` and
`by_booths`) and ultimately `Fiscal.valid`: validity of the packed ledger.
Thus there are sufficient criteria for validity using the original
(unpacked) slots (e.g., testing panels of them, as in `Rooms`).

Batching of contact credentials uses that the definition of a kernel in a batch
uses *only* intersections of pullbacks along projections. Thus the `Swivel` test
(matching realized kernels across gauge changes moved by any two
moves with disjoint image regions) batches as well: read these intersections
on both wire systems by exactness, using commuting squares with the projections.
In these squares, each axis's projection is itself passive and therefore
interchanges with even an active gauge change on the other axis.
-/

variable {R S E : Ac.{0}} [Tensor R] [Abel R] [Measured R]
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {t : Tax R S} {s : Pocketlet T r} {v w : Venue.{0} d r}

namespace Bundling

structure Tag (_d : Stored T A) (t : Tax R S) where
  lo : R
  hi : S
  twist : IsoA (F (t lo)) (F hi)

variable {x y : Tag d t}

structure Arrow (x y : Tag d t) where
  lo : Mor x.lo y.lo
  hi : Mor x.hi y.hi
  square : x.twist.hom ≫ₐ F.map hi = F.map (t.map lo) ≫ₐ y.twist.hom

def self (x : Tag d t) : Arrow x x :=
  ⟨aid _, aid _, by rw [F.map_aid,t.toAF.map_aid,F.map_aid,Mor.seq_aid,Mor.aid_seq]⟩

omit [Abel E] [Measured E] in
lemma move (p : Arrow x y) (m) :
    d.move m x.twist.hom ≫ₐ F.map p.hi =
      F.map (t.map p.lo) ≫ₐ d.move m y.twist.hom := by
  have h := congrArg (d.move m) p.square
  rwa [d.move_seq,d.move_seq,d.move_passive,d.move_passive] at h

def turn (x y : Tag d t) (m n) :=
  A.mapIso (d.moveIso m x.twist) (d.moveIso n y.twist)

omit [Abel E] [Measured E] in
lemma turn_square {x' y' : Tag d t} (p : Arrow x x') (q : Arrow y y') (m n) :
    (turn x y m n).hom ≫ₐ F.map (p.hi ⊗ₐ q.hi) =
      F.map (t.map p.lo ⊗ₐ t.map q.lo) ≫ₐ (turn x' y' m n).hom := by
  simp only [turn, A.mapIso_hom, Stored.moveIso_hom]
  rw [← A.map_passive, ← A.map_passive,
    ← A.map_seq _ _ _ _ (.passive_left ..), move, move, A.map_seq _ _ _ _ (.passive_right ..)]

variable {I : Type} [Finite I] {bank : Bank R}

/-- Contact credential at one mask. -/
structure Covered (bank : Bank R) (x y : Tag d t)
    (U : Sb (x.lo ⊗ₒ y.lo)) (V : Sb (x.hi ⊗ₒ y.hi)) (α β : ℝ) : Prop where
  test : Swivel d x.twist y.twist (F.sub (t.liftCut U)) (F.sub V)
  mass : α = β
  credit : bank U 0

lemma lift_meet {a b : R} (t : Tax R S) (U : I → Sb (a ⊗ₒ b)) :
    t.liftCut (meet U) = meet (fun i => t.liftCut (U i)) := by
  unfold Tax.liftCut
  rw [sub_meet t.scale.exact,pull_meet]

omit [Measured E] in
theorem combine (he : F.Exact) (hc : Bank.Closed bank)
    {X Y : I → Tag d t} (p : ∀ i, Arrow x (X i)) (q : ∀ i, Arrow y (Y i))
    {U : ∀ i, Sb ((X i).lo ⊗ₒ (Y i).lo)} {V : ∀ i, Sb ((X i).hi ⊗ₒ (Y i).hi)}
    {α β : I → ℝ} (h : ∀ i, Covered bank (X i) (Y i) (U i) (V i) (α i) (β i)) :
    Covered bank x y
      (meet fun i => ((p i).lo ⊗ₐ (q i).lo).pull (U i))
      (meet fun i => ((p i).hi ⊗ₐ (q i).hi).pull (V i))
      (∑ᶠ i, α i) (∑ᶠ i, β i) where
  mass := congrArg _ (show α = β from funext fun i => (h i).mass)
  credit := meet_induction _ (fun w => bank w 0) (hc.top ..)
    (fun _ _ => hc.inf) (fun i => hc.pull _ _ (h i).credit)
  test := by
    constructor
    intro m n hd
    change (turn x y m n).hom.push _ = _
    rw [← (turn x y m n).hom_epic.push_pull (F.sub (meet _))]
    congr 1
    rw [lift_meet, sub_meet he, sub_meet he, pull_meet]
    refine congrArg meet (funext fun i => ?_)
    have hi : (turn (X i) (Y i) m n).hom.push _ = _ := (h i).test.test m n hd
    rw [Tax.liftCut_pull, he.sub_pull, he.sub_pull, ← Mor.seq_pull,
      turn_square, Mor.seq_pull, ← hi, (turn ..).hom_monic.pull_push]

abbrev tag {z : Venue d r} (x : Mint t z) (i : x.ix) : Tag d t :=
  ⟨_,_,x.twist i⟩

def proj (x : Mint.{0,0} t (s.shrink v)) (f : I → x.ix) (i) :
    Arrow (tag x.pack (Batch.sum f)) (tag x (f i)) :=
  ⟨bipro.proj (x.wire ∘ f) i,bipro.proj (x.target ∘ f) i,x.proj f i⟩

theorem both (he : F.Exact) (hc : Bank.Closed bank)
    {x : Mint.{0,0} t (s.shrink v)} {y : Mint.{0,0} t (s.shrink w)} {M : Type}
    (a : Deal x.lodge.down y.lodge.down M) (c : Deal v.hall w.hall M)
    (test : x.Swivels y a (s.deal c))
    (credit : ∀ i j ω, bank (a.ker i j ω) 0) :
    x.pack.Swivels y.pack (packDeal a) (s.deal c.batch) ∧
      (∀ i j ω, bank ((packDeal a).ker i j ω) 0) := by
  have sing (ω i j) : Covered bank (tag x i) (tag y j)
      (a.ker i j ω) (c.ker (x.idx i) (y.idx j) ω)
      (a.mass i j ω) (c.mass (x.idx i) (y.idx j) ω) :=
    ⟨test.test i j ω, test.mass i j ω, credit i j ω⟩
  have right (ω i) (j : Batch y.lodge.down) : Covered bank (tag x i) (tag y.pack j)
      (a.batchR.ker i j ω) (c.batchR.ker (x.idx i) (y.pack.idx j) ω)
      (a.batchR.mass i j ω) (c.batchR.mass (x.idx i) (y.pack.idx j) ω) := by
    cases j with
    | unit j => exact sing ω i j
    | sum f =>
      exact combine he hc (fun _ => self (tag x i)) (proj y f) (fun j => sing ω i (f j))
  have all (i : Batch x.lodge.down) (j : Batch y.lodge.down) (ω) :
      Covered bank (tag x.pack i) (tag y.pack j)
        (a.batch.ker i j ω) (c.batch.ker (x.pack.idx i) (y.pack.idx j) ω)
        (a.batch.mass i j ω) (c.batch.mass (x.pack.idx i) (y.pack.idx j) ω) := by
    cases i with
    | unit i => exact right ω i j
    | sum f =>
      exact combine he hc (proj x f) (fun _ => self (tag y.pack j)) (fun i => right ω (f i) j)
  exact ⟨⟨fun i j ω => (all i j ω).test, fun i j ω => (all i j ω).mass⟩,
    fun i j ω => (all i j ω).credit⟩

end Bundling

public theorem Mint.Swivels.pack
    {x : Mint.{0,0} t (s.shrink v)} {y : Mint.{0,0} t (s.shrink w)} {M : Type}
    {a : Deal x.lodge.down y.lodge.down M} (c : Deal v.hall w.hall M)
    (h : x.Swivels y a (s.deal c)) (he : F.Exact) :
    x.pack.Swivels y.pack (packDeal a) (s.deal c.batch) := by
  let bank : Bank R := fun _ _ => True
  have hc : Bank.Closed bank := by constructor <;> intros <;> trivial
  exact (Bundling.both he hc a c h (fun _ _ _ => trivial)).1

public theorem Ledger.Fiscal.valid
    {x y u : Venue.{0} d r} {M : Type} {l : Ledger.{0,0} t s x y u M}
    {Dx : Deal x.hall y.hall M} {Du : Deal y.hall u.hall M}
    (h : l.Fiscal Dx Du) (hx : x.hall.Good) :
    l.pack.Valid Dx.batch Du.batch := by
  have he : F.Exact := hx.scale.exact
  have o := Bundling.both he h.closed l.ordinary Dx h.ordinary h.credit
  have p := Bundling.both he h.closed l.paid Du h.paid h.paid_credit
  exact {
    xcovers := h.xcovers
    ycovers := h.ycovers
    ucovers := h.ucovers
    closed := h.closed
    ordinary := o.1
    paid := p.1
    credit := o.2
    paid_credit := p.2
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
