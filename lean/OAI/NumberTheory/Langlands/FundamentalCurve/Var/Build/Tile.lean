module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scatter


/-!
# Tiles, exits and footprints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape

/-- Single-leaf exit choice. `none`: pay whole leaf. -/
abbrev Band := Option (ℝ × ℝ)

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]

/-- Setup at one tick for leaves of all widths. -/
structure Deck (t : VTape R G) where
  cell : ℝ → Ctx R.Bundle
  leg (w) : Emb (t.leaf w) (cell w)
  space {w} : 0 < w → mass (cell w) = w
  ker (w) (b : Band) : (cell w).space.Cut
  void (w) : ker w none = ⊥

variable {t : VTape R G} {D : Deck t} {ι : Type}

/-- Positive-width leaf placed in context. -/
structure Tile (D : Deck t) (x : Ctx R.Bundle) where
  w : ℝ
  pos : 0 < w
  e : Emb (D.cell w) x

namespace Tile
variable (p : Tile D x)

def root (D : Deck t) {w} (h : 0 < w) : Tile D (D.cell w) := ⟨w,h, .refl _⟩

def map (f : Emb x y) : Tile D y := ⟨p.w, p.pos, p.e.trans f⟩

def seat : t.Seat x := .put p.pos.le ((D.leg p.w).trans p.e)

def kern (b : Band) : x.space.Cut := cyl[p.e] (D.ker p.w b)

lemma kern_none : p.kern none = ⊥ := by rw [kern, D.void, insertA_bot]

lemma seat_map (f : Emb x y) : (p.map f).seat = p.seat.map f := rfl

lemma kern_map (f : Emb x y) (b : Band) : (p.map f).kern b = cyl[f] (p.kern b) :=
  insertA_trans _ p.e f _

end Tile

/-- Mutually disjoint leaves. -/
def Separate (p : ι → Tile D x) : Prop := Pairwise fun i j ↦ (p i).e.Disjoint (p j).e

variable (p : ι → Tile D x)

abbrev seats := fun i ↦ (p i).seat
abbrev widths := fun i ↦ (p i).w

/-- Portion of rank coming from other factors. -/
def extra (s : Finset ι) := mass x / ∏ i ∈ s, (p i).w

lemma widths_pos (s : Finset ι) : 0 < ∏ i ∈ s, (p i).w := Finset.prod_pos fun _ _ ↦ Tile.pos _

lemma extra_nonneg (s : Finset ι) : 0 ≤ extra p s :=
  div_nonneg (mass_nonneg x) (widths_pos p s).le

lemma extra_insert [DecidableEq ι] {s : Finset ι} {i} (hi : i ∉ s) :
    extra p (insert i s) = extra p s / (p i).w := by
  unfold extra
  rw [Finset.prod_insert hi, mul_comm, div_mul_eq_div_div]

def feet (s : Set ι) : Set x.pos := {l | ∃ i ∈ s, l ∈ Set.range (p i).e}

namespace Separate
variable {p}

lemma scatter (h : Separate p) (s : Finset ι) : Scatter s (seats p) (widths p) where
  pos _ _ := Tile.pos _
  put i _ := ⟨_,_,rfl⟩
  inj := by
    intro i hi j hj he
    by_contra ne
    exact h ne _ _ (Option.some.inj he)

def wire (h : Separate p) := wiring (feet p)
  (by rintro S T st l ⟨i,hi,r⟩; exact ⟨i, st hi, r⟩)
  (by
    rintro s l ⟨i,hi,a,rfl⟩ ⟨j,hj,b,he⟩
    exact h (fun n : j = i ↦ hi (n ▸ hj)) b a he)

variable (h : Separate p) {s : Set ι} {i j : ι}

lemma on_kern (hi : i ∈ s) (b : Band) : h.wire.on_ s ((p i).kern b) :=
  lives_cyl (s := feet p s) (p i).e (fun l ↦ ⟨i,hi,l,rfl⟩) _

lemma lives_off {X : x.space.Cut} (hx : h.wire.on_ s X) (hi : i ∉ s) :
    Lives (Set.range (p i).e)ᶜ X := by
  intro u e g
  apply hx
  rintro l ⟨j,hj,a,rfl⟩
  apply g
  rintro ⟨b,he⟩
  exact h (fun n : i = j ↦ hi (n ▸ hj)) b a he

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

section
variable [Arith.Coherent R]

lemma on_edge (hi : i ∈ s) (hj : j ∈ s) (P : LProfile G) :
    h.wire.on_ s (t.edge (seats p i) (seats p j) P) := by
  unfold seats Tile.seat
  rw [edge]
  split
  · change Lives (feet p s) _
    apply lives_cyl
    rintro (l|l)
    · exact ⟨j,hj,(D.leg _ l),rfl⟩
    · exact ⟨i,hi,(D.leg _ l),rfl⟩
  · exact h.wire.top

lemma on_sec (I : Finset ι) (P : ι → ι → LProfile G) :
    h.wire.on_ (↑I) (t.sec I (seats p) P) :=
  h.wire.infs fun _ hi ↦ h.wire.infs fun _ hj ↦ h.on_edge hi hj _

end

variable [Arith.Compatible R]

include h in
lemma rk_sec (v : t.Valid) (I : Finset ι) (P : ι → ι → LProfile G) :
    rk (t.sec I (seats p) P) = extra p I * t.rank I (widths p) P :=
  (h.scatter I).rk_sec v _

end Separate

def Deck.pay (D : Deck t) (w : ℝ) (b : Band) : ℝ :=
  w - rk (D.ker w b)

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Arith.Compatible R]

/-- Fresh cell with section condition. -/
def Deck.screen (D : Deck t) (w : ℝ) (x : Ctx R.Bundle) (X : x.space.Cut) :
    (x.pair (D.cell w)).space.Cut :=
  cyl[(Emb.refl x).pair (D.leg w)] (t.k.sections t.s w x.space X)

/-- The kernel costs enough to force a shortened width. -/
def Deck.Cuts (D : Deck t) (w : ℝ) (b : Band) (w' : ℝ) : Prop :=
  D.ker w b = ⊥ ∨
  (0 < w' ∧ ∀ x : Ctx R.Bundle, ∀ X : x.space.Cut, x.Neutral → t.s.Core x.space X →
    rk (D.screen w x X ⊓ cyl[inr x _] (D.ker w b)) ≤
      rk (t.k.sections t.s w' x.space X) / t.k.mult)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
