module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.CompleteDef

/-!
# Partial presentations and pairing data

We allow numerical errors here. The quantitative pairing theorem will
absorb these with constants depending only on formats (using
localization in the proof). This permits comparing different orders of
limits without commuting cuts through a limit at an atom.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open _root_.CategoryTheory

section

variable {C : TriCat.{0}} (P : Price C)

/-- Low cone readout at the half-integer cut. -/
def low {X Y : C.ac} (f : Mor X Y) : C :=
  P.lower (1 / 2) (C.coneObj f.untri)

/-- Error bound on the gap. -/
def Gap {X Y : C.ac} (f : Mor X Y) (e : ℝ) : Prop :=
  P.mass (P.upper (1 / 8) (low P f)) ≤ e ∧
  P.mass (P.lower (7 / 8) (P.upper (1 / 2) (C.coneObj f.untri))) ≤ e

/-- Arrow to that low readout. -/
def IsLow {X Y : C.ac} (f : Mor X Y) (q : Mor Y (C.pack (low P f))) : Prop :=
  let Z := C.coneObj f.untri
  ∃ g : C.unpack Y ⟶ Z, ∃ h : P.upper (1/2) Z ⟶ Z, ∃ k : Z ⟶ low P f,
    C.tri f.untri g ∧ C.tri h k ∧ q.untri = g ≫ k


lemma exists_isLow {X Y : C.ac} (f : Mor X Y) : ∃ q, IsLow P f q := by
  obtain ⟨g, hg⟩ := C.coneObj_tri f.untri
  obtain ⟨h,k,hk⟩ := (P.cut (1/2) (C.coneObj f.untri)).2.2
  exact ⟨C.packMor (g ≫ k), g,h,k, hg,hk,rfl⟩

/-- An object has positive values up to error `e` at each cohomology. -/
def Screen.ClosePos {s : Format} {E : Ac.{0}} [Abel E] [Measured E]
    (R : Screen s C E) (X : C.ac) (e : ℝ) : Prop :=
  ∀ i j, j ≠ 0 → len E (obs (R.view i) (C.unpack X) j) ≤ e

end

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {s t : Format} {b c : Base S}

/-- Partial presentation arrow as data independent of a particular grid. -/
structure Request (b : Base S) (a : S) where
  tgt : b.cat.ac
  arrow : Mor (b.w a) tgt

variable {x : Station b s} {y : Station c t}

/-- Drive by a programmed spectator. -/
def Request.widen {Y a : S} (u : Request b (Y ⊗ₒ a))
    (p : Program Y) (h : len S p.bat = 1) : Request b (p.wire ⊗ₒ a) :=
  ⟨u.tgt, b.w.map (tAssoc _ _ _).hom ≫ₐ (b.insert _ _ h).hom ≫ₐ u.arrow⟩

/-- The composite whose low is read. -/
def Request.play {Y a : S} (u : Request b (Y ⊗ₒ a))
    (p : Program Y) (h : len S p.bat = 1) :
    Mor (b.w (p.cut.obj ⊗ₒ a)) u.tgt :=
  b.w.map (p.cut.incl ▷ₐ a) ≫ₐ (u.widen p h).arrow

namespace Station

variable (x) {a : S}

/-- Accuracy on a request. -/
structure Fits (U : x.layout.Mask a) (u : Request b a) (e : ℝ) : Prop where
  epi (i) : len x.coeff ((x.seed.output u.arrow i).range.quot) ≤ e
  mask (i) : (len x.coeff).sbDist (x.real.sub (U i)) (x.seed.output u.arrow i).ker ≤ e

/-- A request is presented by a positive object with some accuracy. -/
structure Partial (U : x.layout.Mask a) (u : Request b a) (e : ℝ) : Prop extends
    x.Fits U u e where
  pos : x.grid.Pos u.tgt

end Station

/-- Pair data at one level (register `wire` may grow with accuracy). -/
structure Pad (x : Station b s) (y : Station c t) where
  reg : S
  masks : Masks x.layout y.layout reg

namespace Pad

variable (d : Pad x y)

def swap : Pad y x := ⟨d.reg, d.masks.swap⟩

/-- Column request mask. -/
abbrev col (j : t.Label) : x.layout.Mask (y.wire j ⊗ₒ d.reg) :=
  fun i => d.masks i j

abbrev box := d.masks s.box t.box

abbrev Req := Request b (y.box ⊗ₒ d.reg)

def Partial (u : d.Req) (e : ℝ) : Prop := x.Partial (d.col t.box) u e


def Positive (e : ℝ) : Prop :=
  ∀ j, ∃ u, x.Partial (d.col j) u e

def Credit (bank : Bank S) (e : ℝ) : Prop :=
  ∀ j, ∃ c ≤ e, bank (d.masks s.box j) c

structure Duplex (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  left : d.Positive e
  right : d.swap.Positive e

structure Ok (bank : Bank S) (e : ℝ) : Prop extends d.Duplex e where
  credit : d.Credit bank e
  swap_credit : d.swap.Credit bank e

def Tracks (p : Run x) (e : ℝ) : Prop :=
  ∀ j, p.score (d.masks s.box j) ≤ 2 * e

/-- Symmetric double cost. -/
def read (p : Run x) (q : Run y) : ℝ := p.p.read q.p (len S) d.box

/-- Budget bound from the given masks. -/
def size : ℝ := len S d.box.quot

/-- Playback in `x` by `y` program. -/
def listen (u : d.Req) {ψ : c.cat → ℝ} (q : Run y) (h : q.Sound ψ) : b.cat :=
  low x.price (u.play q.p h.battery)

end Pad

/-- Approximate isomorphism carried by an arrow on quotients. -/
structure Near {X Y : S} (f : Mor X Y) (U : Sb X) (V : Sb Y) (e : ℝ) : Prop where
  pull : (len S).sbDist U (f.pull V) ≤ e
  epi : len S (f.range ⊔ V).quot ≤ e

def Pad.Copies (d d' : Pad x y) (e : ℝ) : Prop :=
  ∃ f : Mor d.reg d'.reg, ∀ i j,
    Near (x.wire i ◁ₐ (y.wire j ◁ₐ f)) (d.masks i j) (d'.masks i j) e

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
