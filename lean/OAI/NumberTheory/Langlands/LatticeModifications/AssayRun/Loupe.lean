module

public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Fixed design trials

Primitives. Once a design has been fixed we have a fixed finite inventory
(`Loupe.pool`) of positive letters, and a zoom schedule along an ultrafilter.
The widths and microscopic exponents are fixed at this stage; it is
the zooms and measurements themselves that are varying. We will trial
the space for each *word*, i.e. subset of this pool.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun


open Supply
open Filter Topology
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- One microscope trial. -/
structure Loupe (I : Type) where
  frame : UFrame I
  pool : Badges
  zoom : I → Badge → ℕ

namespace Loupe

abbrev f (L : Loupe I) : Filter I := L.frame.f

/-- The sigils corresponding to a word, with the given zooms filled in. -/
def letters (L : Loupe I) (A : Badges) (i : I) : Sigils :=
  A.withZoom (L.zoom i)

@[simp] theorem forget_letters (L : Loupe I) (A : Badges) (i : I) :
    (L.letters A i).forget = A := Badges.forget_withZoom ..

variable {L : Loupe I} {f : Face} {A : Badges}

def microscope (L : Loupe I) (a : Badge) (i : I) : Micro :=
  (Terrain.lens (L.zoom i)).micro a

def faster (L : Loupe I) (a b : Badge) : Prop :=
  FasterChip L.frame a.chip (L.microscope a) b.chip (L.microscope b)

/-- Good speeds. -/
structure Calibrated (L : Loupe I) (F : Face) : Prop where
  ci : L.frame.CI
  sub : L.pool.face ⊆ F
  distinct : Set.InjOn Badge.exp (L.pool : Set Badge)
  big : ∀ a ∈ L.pool, BigMicro L.frame (L.microscope a)
  separate : ∀ a ∈ L.pool, ∀ b ∈ L.pool, a ≠ b → L.faster a b ∨ L.faster b a

lemma Calibrated.on (h : L.Calibrated f) (s : A ⊆ L.pool) :
    Terrain.On L.frame f A L.zoom :=
  Terrain.On.sub (A := L.pool)
    ⟨h.sub, h.big, fun a u b v _ => h.separate a u b v,
      .canonical h.big (fun _ _ => rfl)⟩ s

def reindex (L : Loupe I) (r : V.Reindex L.frame) : Loupe J :=
  ⟨V, L.pool, L.zoom ∘ r⟩

lemma Calibrated.reindex (h : L.Calibrated f) (r : V.Reindex L.frame) :
    (L.reindex r).Calibrated f where
  ci := by
    have := h.ci
    exact r.ci
  sub := h.sub
  distinct := h.distinct
  big _ a := (h.big _ a).reindex r
  separate _ a _ b e := by
    rcases h.separate _ a _ b e with v | v
    · exact .inl (FasterChip.reindex v r)
    · exact .inr (FasterChip.reindex v r)

variable {S : I → Script}

/-- All tests pass at all words. -/
def Exam (L : Loupe I) (q : ∀ i, Agenda (S i)) (x : ∀ i, (S i).Plan) : Prop :=
  ∀ A : Badges, A ⊆ L.pool →
    Agenda.Pass q L.frame (L.letters A) (fun i => x i (L.letters A i))

end Loupe

/-- Trial at design `i` on a deck's calendar. -/
def design (d : Deck U) (i : I) : Loupe I where
  frame := d.epoch.inn i
  pool := (d.tray i).badges
  zoom j := (d.tray j).badgeZoom

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
