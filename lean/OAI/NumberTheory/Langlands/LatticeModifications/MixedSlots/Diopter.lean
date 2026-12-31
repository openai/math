module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# The lens of a mixed piece

This is how the sweeps will see the colors and the price correction.
We'll relate this to model prices later.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Campaign
open FieldSetup.Scope.Quake

private lemma same_voltage {q : l.Quake} (h : q.Complete) (x y : q.Pair)
    (s : Bool) (eq : x.string s = y.string s) :
    q.vchg x = q.vchg y := by
  have : x = {y with label := x.label} := (h s).injective (Site.ext eq rfl)
  rw [this]
  unfold vchg
  apply congrArg
  funext v
  exact propext ⟨fun a => ⟨a.ordinary, a.aux, fun e g => a.flip e g⟩,
    fun a => ⟨a.ordinary, a.aux, fun e g => a.flip e g⟩⟩

namespace Piece

variable (w)

abbrev quake (b : w.B) (i : w.Slots b) := (w.rise b).quake (w.tags b) i

lemma legal (b) (i) : (w.quake b i).Legal :=
  ((w.word b).gallery i i.2).legal

lemma complete (b) (i) : (w.quake b i).Complete :=
  Open.complete (w.legal b i).orders

variable (s : w.Face)

abbrev sheet := w.scene s w.tags

abbrev view (b : w.B) : Viewlet ((w.key b).scope l) (w.word b).shape (w.Slots b) :=
  ⟨(·.1), s b, fun i => (w.rise b).neutral i _⟩

lemma views (b : w.B) : (w.view s b).Views (w.badges b).slots :=
  ⟨fun i => i.2, fun i => ⟨i, rfl⟩, Subtype.val_injective⟩

abbrev page (b) := (w.rise b).scene (s b) (w.tags b)

lemma sees (b) : (w.view s b).Sees (w.word b).v (w.page s b) :=
  Viewlet.Sees.refl

def record (b) (x : (w.page s b).Strings) : (w.rise b).Sites (w.tags b) :=
  fun i => ((w.complete b i).proj (s b i)).symm ⟨x i, Classical.ofNonempty⟩

lemma record_strings (b) (x) : Rise.strings (s b) (w.record s b x) = x :=
  funext fun i => congrArg Site.string (((w.complete b i).proj (s b i)).apply_symm_apply _)

lemma strings_surjective :
    Function.Surjective (w.strings s (z := w.tags)) := by
  intro x
  exact ⟨fun b => w.record s b (w.restrict s b x),
    funext fun i => congrFun (w.record_strings s i.1 (w.restrict s i.1 x)) i.2⟩

/-- Opposite chip widths seen from `s`, signed according to exchange direction. -/
def counter (b) (j : (w.rise b).Panel) :=
  if s b j.1 then -w.palette b (!s b j.1) j else w.palette b (!s b j.1) j

def volt (b) (x : (w.page s b).Strings) : ℝ :=
  ∑ j, w.counter s b j * (w.quake b j.1).vchg (w.record s b x j.1) j.2

lemma volt_strings (b) (x) : w.volt s b (Rise.strings (s b) x) =
    ∑ j, w.counter s b j * (w.quake b j.1).vchg (x j.1) j.2 := by
  refine Finset.sum_congr rfl fun j _ => congrArg (w.counter s b j * ·)
    (congrFun (same_voltage (w.complete b j.1) _ (x j.1) (s b j.1) ?_) _)
  exact congrFun (w.record_strings s b _) j.1

def lens : Lens (w.sheet s) where
  b := 1
  w := -(w.shape s).signed (w.total s)
  V x := ∑ b, w.volt s b (w.restrict s b x)

abbrev rim (b) := (w.lens s).w ∘ w.panel s b

lemma lens_width :
    -(w.shape s).signed (w.lens s).w = w.total s := by
  unfold lens
  rw [map_neg, neg_neg, Shape.signed_signed]

/-- The lens matches, blockwise, the curvature and voltage of the job. -/
def Tuned : Prop := ∀ (s : w.Face) b, (w.view s b).Matched (w.word b).v
    (w.word b).s (w.word b).x ⊤ (w.badges b) (w.page s b) (w.rim s b) (w.volt s b)

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
