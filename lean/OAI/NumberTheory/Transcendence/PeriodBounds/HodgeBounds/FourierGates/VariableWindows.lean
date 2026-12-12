module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.BidiskMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariationBounds

/-!
# VariableWindows: a window count constant only in the ultrafilter

Supplements *Arithmetic estimates* §12.2-3. We cover actual presentations and the
completed amplified space (continuity extension of subquotients).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice Circuit TensorArrays Filter

variable {ι : Type} {F : Pod ι}

/-- The `board` is for working at the limit count throughout. -/
structure VariableWindows (F : Pod ι) where
  board : Board ι
  count : ι → ℕ
  pos : ∀ i, NeZero (count i)
  stable : ∀ᶠ i in F.b.U, count i = board.P

namespace VariableWindows
attribute [instance] pos
variable (w : VariableWindows F)

abbrev N (i) := w.count i * w.board.m i

abbrev field := rack w.N
abbrev belt := F.safe w.field
abbrev rackW := w.board.Rack F
abbrev Index := Fin w.board.P

/-- A window chosen along the indices. -/
def Label (p : w.Index) :=
  { l : ∀ i, Fin (w.count i) // ∀ᶠ i in F.b.U, (l i).val = p.val }

variable {w} {p : w.Index}

abbrev Label.tail (l : w.Label p) :=
  F.safe (rack fun i => span (l.val i) (w.board.m i))

private lemma rack_peer (a b : ι → ℕ) [∀ i, NeZero (a i)] [∀ i, NeZero (b i)]
    (h : ∀ᶠ i in F.b.U, a i = b i) :
    ComparableDims F.W.thermalScale (rack a) (rack b) :=
  ComparableDims.of_tendsto one_pos (tendsto_const_nhds.congr' (h.mono fun i hi => by
    dsimp only
    rw [rack_dim, rack_dim, hi, div_self (Nat.cast_ne_zero.mpr (NeZero.ne (b i)))]))

lemma peer (w : VariableWindows F) : ComparableDims F.W.thermalScale w.belt w.rackW :=
  (rack_peer w.N w.board.N (w.stable.mono fun i hi => by rw [N, hi])).trans
    (belt_peer ..)

namespace Label
variable (l : w.Label p)
lemma peer : ComparableDims F.W.thermalScale l.tail w.rackW := by
  refine ComparableDims.trans ?_ (aisle_peer p _)
  refine rack_peer _ _ ?_
  filter_upwards [w.stable,l.property] with i e k
  dsimp [span]
  simp only [k]
  rw [e]

def edge : Chop F w.belt l.tail :=
  .pull (fun i => cut (l.val i) (w.board.m i)) (w.peer.trans l.peer.symm) (fun _ => cut_iso ..)

def window : Chop F l.tail w.rackW :=
  .push (fun i => see (l.val i) (w.board.m i)) l.peer (fun _ => see_epi ..)

/-- The actual subquotient. -/
abbrev ip (X : Frame ι) (i) :
    Tablet (w.field i × X i) → Tablet (w.rackW i × X i) :=
  Reel.ip { w.board with P := w.count i, pos := w.pos i } X (l.val i) i

end Label

variable (w)

/-- Forecast on the full array. -/
def turn : Chop F w.belt w.belt :=
  .push (fun i => dft (w.N i)) (.refl _) fun _ => dft_mul_conjTranspose _

variable [OperatorBounds]

/-- Register at any scale. Use same scale on full array and rack. -/
abbrev In (X : Frame ι) (d : Bulk ι) := TensorArrays.Tray F.C.mood d (w.field.toFrame.prod X)
abbrev Out (X : Frame ι) (d : Bulk ι) := TensorArrays.Tray F.C.mood d (w.board.win.toFrame.prod X)

abbrev TestFamily := ∀ r : w.Index, w.Label r

structure Literal (X : Frame ι) (d : Bulk ι) (s : w.TestFamily) : Prop where
  apply {a} (t : w.In X d a) (p : w.Index) :
    w.Out X d (fun i => (s p).ip X i (a i))
  choice {a} (t : w.In X d a) {p : w.Index} (l : w.Label p)
      (u : w.Out X d (fun i => l.ip X i (a i))) :
    u.lat F.C = (apply t p).lat F.C
  direct (a : ∀ i, w.field i → Tablet (X i)) (t : w.In X d (fun i => strip (a i))) :
    Antitone (fun p => (apply t p).lat F.C)
  bound {a b} (t : w.In X d a) (u : w.In X d b) (r : ℝ) :
    ∑ p, call ((apply t p).lat F.C) ((apply u p).lat F.C) r ≤
      call (t.lat F.C) (u.lat F.C) r

variable [Stabilize.{1,1}] {c : Pitch F} {s : c.Stock} {X : Safe F.C.mood}

/-- Actual innovation. -/
def read {p : w.Index} (l : w.Label p) (x : s.P (w.belt ◇ X)) : s.P (w.rackW ◇ X) :=
  l.window.act (l.edge.act (w.turn.act x))

abbrev hodgeEstimate (σ : w.TestFamily) (p : w.Index) :=
  w.read (s := s) (X := X) (σ p)

universe u

/-- Labels in a compact space supplied for both boards together.
Extended to irrelevant counts for convenience to make the agreement
automatic on indices where counts agree.
-/
abbrev Recipe (K : Type u) :=
  ∀ i (r : ℕ), Fin (r * w.board.m i) → K

variable (s X)

structure Soundings (σ : w.TestFamily) : Prop where
  flag : Flag (w.hodgeEstimate (s := s) (X := X) σ)
  choice {p : w.Index} (l : w.Label p) (x : s.P (w.belt ◇ X)) :
    w.read l x = w.hodgeEstimate σ p x
  mono_bends (t : s.Tray) (a : Notes w.belt (X ◇ t.reg)) {x} :
    Models a.stack x → Antitone (fun p => w.hodgeEstimate σ p (s.bends t x))
  mono_solo (a : Notes w.belt X) {x} :
    Models a.stack x → Antitone (fun p => w.hodgeEstimate σ p (s.solo x))
  turns_copies (x : s.P X) :
    w.turn.act (s.copies _ x) = s.copies _ x
  fix {K : Type u} [MetricSpace K] [CompactSpace K] (hl : Loose F w.belt) (r : w.Recipe K)
      (f : K → s.P X) (hf : Continuous f) (y z) :
    ArrayOf w.belt (pick F.b.U w.field (fun i => r i (w.count i)) f) y →
    ArrayOf (w.board.Belt F) (pick F.b.U w.board.all (fun i => r i w.board.P) f) z →
    ∀ p, w.hodgeEstimate σ p y = w.board.I p z

end VariableWindows

universe v

structure LouverLaw : Prop where
  names {ι : Type} {F : Pod ι} (w : VariableWindows F) :
    Nonempty w.TestFamily ∧
    (∀ l : ∀ i, Fin (w.count i), ∃ p, ∃ r : w.Label p, r.val = l) ∧
    (Loose F w.belt ↔ Loose F (w.board.Belt F))
  cover {ι : Type} {F : Pod ι} (w : VariableWindows F) {K : Type v} (z : ∀ i, w.belt i → K) :
    ∃ r : w.Recipe K, (fun i => r i (w.count i)) = z
  literal {ι : Type} [OperatorBounds] {F : Pod ι} (w : VariableWindows F) (X : Frame ι)
    (d : Bulk ι) (σ : w.TestFamily) : w.Literal X d σ
  sound {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι} (w : VariableWindows F) {c : Pitch F}
    (s : c.Stock) (X : Safe F.C.mood) (σ : w.TestFamily) :
    w.Soundings.{v} s X σ

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
