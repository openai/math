module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.TrimmedHeight
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureOn
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests


public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open scoped Alphabet
open LimitStates

variable [Digit]

@[expose] section

variable {α β : Type*}

def asBatch {U : Ultrafilter α} (K : LogScale U) (A : α → Arena) : Batch α :=
  ⟨asScale K, A⟩

namespace LimitStates.Batch

variable (B : Batch α)

/-- Arena and scale assumptions for the macroscopic pad API. -/
class VanishingBatch where
  weight : Tendsto B.weight B.U (𝓝 0)
  flare (i) : (B.arena i).FlagInterpolation
  fold (i) : (B.arena i).Fold

attribute [implicit_reducible] VanishingBatch.fold
attribute [instance] VanishingBatch.flare VanishingBatch.fold

def pull {V : Ultrafilter β} (r : RK B.U V) : Batch β :=
  ⟨r.scale B.toScale, fun i => B.arena (r.f i)⟩

def deepIn (u : Inner α) : Batch (α × ℕ) :=
  B.pull (u.rk B.U)

abbrev belowIn (u : Inner α) : Ht B.U →ₗ[ℝ] Ht (B.deepIn u).U :=
  (u.rk B.U).below

abbrev deep : Batch (α × ℕ) := B.deepIn default

abbrev below : Ht B.U →ₗ[ℝ] Ht B.deep.U := B.belowIn default

end LimitStates.Batch
end

variable {α : Type}

@[expose] section

abbrev FullLabels (I : Type) (p : α × ℕ) :=
  Labels (radial p.2 : DigitBand I)

/-- Sequence of pad points. -/
abbrev BandFamily (B : Batch α) (t : Therm) (I : Type) [Finite I] :=
  ∀ i, StateSpace (B.arena i) t I

abbrev ComplexBandFamily (B : Batch α) (t : Therm) (I : Type) [Finite I] :=
  BandFamily B t (I × Bool)

end

variable {B : Batch α} {t : Therm} {I J : Type} [Finite I] [Finite J]

@[expose] section

namespace BandFamily

def length (x : BandFamily B t I) : Ht B.U := B.eval fun i => (x i).length

def Dshift (x : BandFamily B t I) (s : ℝ) (y : BandFamily B t I) : Ht B.U :=
  B.eval fun i => ((x i).Ds s (y i)).toReal

def D (x y : BandFamily B t I) : Ht B.U := x.Dshift 0 y

def sq (x y : BandFamily B t I) : Ht B.U :=
  B.eval fun i => dist (x i) (y i) ^ 2

def restrict (x : BandFamily B t I) (J : α → DigitBand I) :
    Raw B (fun i => Labels (J i)) :=
  fun i => (x i).restrict (J i)

def fullIn (x : BandFamily B t I) (u : Inner α) :
    Raw (B.deepIn u) (FullLabels I) :=
  fun p => (x p.1).restrict (radial p.2)

abbrev full (x : BandFamily B t I) : Raw B.deep (FullLabels I) :=
  x.fullIn default

def act (g : α → Matrix I I ℝ) (x : BandFamily B t I) : BandFamily B t I :=
  fun i => (x i).act (g i)

def label (g : α → Matrix I I ℂ) (x : ComplexBandFamily B t I) : ComplexBandFamily B t I :=
  fun i => (x i).label (g i)

def wire (g : α → Matrix I I ℂ) (x : ComplexBandFamily B t I) : ComplexBandFamily B t I :=
  fun i => (x i).wire (g i)

def dial (x : BandFamily B t I) (s : α → ℝ) : BandFamily B t I :=
  fun i => (x i).dial (s i)

def shift (x : BandFamily B t I) (s : ℝ) : BandFamily B (t.offset s) I :=
  fun i => (x i).shift s

def conj (x : ComplexBandFamily B t I) : ComplexBandFamily B t I :=
  fun i => (x i).conj

def tensor (x : BandFamily B t I) (y : BandFamily B t J) : BandFamily B t (I ⊕ J) :=
  fun i => (x i).tensor (y i)

def ctensor (x : ComplexBandFamily B t I) (y : ComplexBandFamily B t J) : ComplexBandFamily B t (I ⊕ J) :=
  fun i => (x i).ctensor (y i)

def reindex (e : I ≃ J) (x : BandFamily B t I) : BandFamily B t J :=
  fun i => (x i).reindex e

def creindex (e : I ≃ J) (x : ComplexBandFamily B t I) : ComplexBandFamily B t J :=
  fun i => (x i).creindex e

def gradeQ (x : BandFamily B t (I ⊕ J)) : BandFamily B t I :=
  fun i => (x i).gradeQ

def gradeK (x : BandFamily B t (I ⊕ J)) : BandFamily B t J :=
  fun i => (x i).gradeK

def cgradeQ (x : ComplexBandFamily B t (I ⊕ J)) : ComplexBandFamily B t I :=
  fun i => (x i).cgradeQ

def cgradeK (x : ComplexBandFamily B t (I ⊕ J)) : ComplexBandFamily B t J :=
  fun i => (x i).cgradeK

def sliceLow (x : BandFamily B t I) (s : t.Span) : BandFamily B (t.bottom s) I :=
  fun i => (x i).sliceLow s

def sliceHigh (x : BandFamily B t I) (s : t.Span) : BandFamily B (t.top s) I :=
  fun i => (x i).sliceHigh s

def pile (f : J → BandFamily B t I) : BandFamily B t (J × I) :=
  fun i => StateSpace.pile (fun j => f j i)

def cpile (f : J → ComplexBandFamily B t I) : ComplexBandFamily B t (J × I) :=
  fun i => StateSpace.cpile (fun j => f j i)

def family (f : J → BandFamily B t Unit) : BandFamily B t J :=
  fun i => StateSpace.family (fun j => f j i)

def cfamily (f : J → ComplexBandFamily B t Unit) : ComplexBandFamily B t J :=
  fun i => StateSpace.cfamily (fun j => f j i)

def toComplex (x : BandFamily B t I) : ComplexBandFamily B t I :=
  fun i => (x i).toComplex

def sign (x : BandFamily B t I) : BandFamily B t I := by classical exact x.act (fun _ => -1)

def lowOut (x y : BandFamily B t I) : BandFamily B t I := fun i => (x i).lowOut (y i)
def highOut (x y : BandFamily B t I) : BandFamily B t I := fun i => (x i).highOut (y i)
def normalizedLow (x y : BandFamily B t I) : BandFamily B t I := fun i => (x i).normalizedLow (y i)
def normalizedHigh (x y : BandFamily B t I) : BandFamily B t I := fun i => (x i).normalizedHigh (y i)

def Localized (x : BandFamily B t I) : Prop := ∀ᶠ i in B.U, (x i).Localized

/-- Represents an object. -/
structure Live (x : BandFamily B t I) : Prop where
  localized : x.Localized
  self : x.D x = 0
  sign : x.sign.D x = 0

def RMaxwell (x : BandFamily B t I) : Prop := ∀ᶠ i in B.U, (x i).RMaxwell

def Maxwell (x : ComplexBandFamily B t I) : Prop := ∀ᶠ i in B.U, (x i).Maxwell

structure Good (x : ComplexBandFamily B t I) : Prop where
  localized : x.Localized
  maxwell : x.Maxwell

end BandFamily
end

variable [Arena.Facts]

/-- Order classes of macroscopic pad objects. Implemented as the image in
the full-band LimitStates order. By convention in case of no live sequences take
the image of all sequences (with Meso's own default value if inapplicable);
this ensures a total map, and will not be needed for fervent batches. -/
structure FullBand (B : Batch α) (t : Therm) (I : Type) [Finite I] where
  full : Obj B.deep (FullLabels I)
  witness :
    ∃ x : BandFamily B t I, x.full.obj = full ∧ ((∃ y : BandFamily B t I, y.Live) → x.Live)

abbrev ComplexBand (B : Batch α) (t : Therm) (I : Type) [Finite I] :=
  FullBand B t (I × Bool)

namespace FullBand

theorem full_injective : Function.Injective (full : FullBand B t I → _) := by
  rintro ⟨a,_⟩ ⟨b,_⟩ (h : a = b)
  subst h
  rfl

instance : PartialOrder (FullBand B t I) := PartialOrder.lift full full_injective

theorem full_le_full {a b : FullBand B t I} : a.full ≤ b.full ↔ a ≤ b := Iff.rfl

def rep (a : FullBand B t I) : BandFamily B t I := a.witness.choose

theorem obj_rep_full (a : FullBand B t I) : a.rep.full.obj = a.full := a.witness.choose_spec.1

theorem live_rep_of (a : FullBand B t I) (h : ∃ y : BandFamily B t I, y.Live) :
    a.rep.Live := a.witness.choose_spec.2 h

end FullBand

namespace BandFamily

private theorem inhabited_of (x : BandFamily B t I) : Nonempty (FullBand B t I) := by
  by_cases h : ∃ y : BandFamily B t I, y.Live
  · obtain ⟨y,hy⟩ := h
    exact ⟨_, y, rfl, fun _ => hy⟩
  · exact ⟨_, x, rfl, fun hh => (h hh).elim⟩

open Classical in
/-- Object represented by x; for non-live x arbitrary. -/
def obj (x : BandFamily B t I) : FullBand B t I :=
  if h : x.Live then ⟨_, x, rfl, fun _ => h⟩ else Classical.choice (inhabited_of x)

/-- x represents a. -/
structure Shows (x : BandFamily B t I) (a : FullBand B t I) : Prop where
  live : x.Live
  eq : x.obj = a

theorem Live.shows {x : BandFamily B t I} (h : x.Live) : x.Shows x.obj := ⟨h,rfl⟩

theorem Live.full_obj {x : BandFamily B t I} (h : x.Live) : x.obj.full = x.full.obj := by
  rw [obj, dite_eq_left h]

theorem Shows.obj_full {x : BandFamily B t I} {a} (h : x.Shows a) : x.full.obj = a.full :=
  h.live.full_obj.symm.trans (congrArg _ h.eq)

end BandFamily

namespace FullBand

theorem shows_of (a : FullBand B t I) (h : ∃ y : BandFamily B t I, y.Live) : a.rep.Shows a :=
  ⟨a.live_rep_of h, full_injective (((a.live_rep_of h).full_obj).trans a.obj_rep_full)⟩

@[expose] section

def fullIn (a : FullBand B t I) (u : Inner α) :=
  (a.rep.fullIn u).obj

def restrict (a : FullBand B t I) (J : α → DigitBand I) :=
  (a.rep.restrict J).obj

def onBand (a : FullBand B t I) (J : α → Region) :=
  a.restrict (fun i => (J i).all _)

def length (a : FullBand B t I) : Ht B.U := a.rep.length
def Dshift (a : FullBand B t I) (s : ℝ) (b : FullBand B t I) : Ht B.U := a.rep.Dshift s b.rep
def D (a b : FullBand B t I) : Ht B.U := a.rep.D b.rep
def sq (a b : FullBand B t I) : Ht B.U := a.rep.sq b.rep

/-- Can represent by Maxwell states (real). -/
def RMaxwell (a : FullBand B t I) := ∃ x : BandFamily B t I, x.Shows a ∧ x.RMaxwell

/-- Can represent by Maxwell states (complex). -/
def Maxwell (a : ComplexBand B t I) := ∃ x : ComplexBandFamily B t I, x.Shows a ∧ x.Maxwell

/-- Pure in the cap interval on full bands. -/
def Pure (a : FullBand B t I) := ∀ u, (a.fullIn u).PureOn t.l t.u

/-- Both defects have finite macroscopic value. -/
def Local (a b : FullBand B t I) :=
  ∃ c : ℝ, a.D b + b.D a ≤ algebraMap ℝ _ c

instance : Min (FullBand B t I) := ⟨fun a b => (a.rep.lowOut b.rep).obj⟩

instance : Max (FullBand B t I) := ⟨fun a b => (a.rep.highOut b.rep).obj⟩

def act (g : α → Matrix I I ℝ) (x : FullBand B t I) : FullBand B t I :=
  (x.rep.act g).obj

def label (g : α → Matrix I I ℂ) (x : ComplexBand B t I) : ComplexBand B t I :=
  (x.rep.label g).obj

def wire (g : α → Matrix I I ℂ) (x : ComplexBand B t I) : ComplexBand B t I :=
  (x.rep.wire g).obj

def dial (x : FullBand B t I) (s : α → ℝ) : FullBand B t I :=
  (x.rep.dial s).obj

def shift (x : FullBand B t I) (s : ℝ) : FullBand B (t.offset s) I :=
  (x.rep.shift s).obj

def conj (x : ComplexBand B t I) : ComplexBand B t I :=
  (x.rep.conj).obj

def tensor (x : FullBand B t I) (y : FullBand B t J) : FullBand B t (I ⊕ J) :=
  (x.rep.tensor y.rep).obj

def ctensor (x : ComplexBand B t I) (y : ComplexBand B t J) : ComplexBand B t (I ⊕ J) :=
  (x.rep.ctensor y.rep).obj

def reindex (e : I ≃ J) (x : FullBand B t I) : FullBand B t J :=
  (x.rep.reindex e).obj

def creindex (e : I ≃ J) (x : ComplexBand B t I) : ComplexBand B t J :=
  (x.rep.creindex e).obj

def gradeQ (x : FullBand B t (I ⊕ J)) : FullBand B t I :=
  (x.rep.gradeQ).obj

def gradeK (x : FullBand B t (I ⊕ J)) : FullBand B t J :=
  (x.rep.gradeK).obj

def cgradeQ (x : ComplexBand B t (I ⊕ J)) : ComplexBand B t I :=
  (x.rep.cgradeQ).obj

def cgradeK (x : ComplexBand B t (I ⊕ J)) : ComplexBand B t J :=
  (x.rep.cgradeK).obj

def sliceLow (x : FullBand B t I) (s : t.Span) : FullBand B (t.bottom s) I :=
  (x.rep.sliceLow s).obj

def sliceHigh (x : FullBand B t I) (s : t.Span) : FullBand B (t.top s) I :=
  (x.rep.sliceHigh s).obj

def pile (f : J → FullBand B t I) : FullBand B t (J × I) :=
  (BandFamily.pile (fun j => (f j).rep)).obj

def cpile (f : J → ComplexBand B t I) : ComplexBand B t (J × I) :=
  (BandFamily.cpile (fun j => (f j).rep)).obj

def family (f : J → FullBand B t Unit) : FullBand B t J :=
  (BandFamily.family (fun j => (f j).rep)).obj

def cfamily (f : J → ComplexBand B t Unit) : ComplexBand B t J :=
  (BandFamily.cfamily (fun j => (f j).rep)).obj

def toComplex (x : FullBand B t I) : ComplexBand B t I :=
  x.rep.toComplex.obj

end

@[simp] lemma fullIn_default (a : FullBand B t I) : a.fullIn default = a.full := a.obj_rep_full

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
