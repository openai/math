module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Marker
public import OAI.NumberTheory.Langlands.GradeSys.Pad
public import OAI.NumberTheory.Langlands.Flow

/-!
# Copies and markers

Sight at one stage: in a graded window system containing both a plain
(passive) factor and high markers. Each marker has a spot (actual emitted
range), majorized by an independent pad. On monic markers the two coincide
and the ratio is exact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-- Copies into an active slab. H: tile width, G: labels. -/
structure Lens (X S : GradeSys) (G : Type) (H : ℝ) where
  plain : X.Hom S
  pad : Marker G → GradeSys.Pad plain
  spot : Marker G → (w : PosReal) → S.win w
  le (m w) : spot m w ≤ (pad m).slot w
  ratio_le (m) : (pad m).ratio ≤ m.share H
  mass : X.mass = 1

/-- A weighted list of markers at one slab. -/
structure Line (G : Type) (H : ℝ) (B : Shares) where
  mark : B → Marker G
  share (j : B) : (mark j).share H = B.wt j

variable {X S : GradeSys} {G : Type} {H : ℝ} {B : Shares}

def Line.shift [Mul G] (M : Line G H B) (a : ℝ) (g : G) : Line G H B where
  mark j := (M.mark j).shift a g
  share j := by simpa using M.share j

namespace Lens

variable (L : Lens X S G H)

def patch (M : Line G H B) : GradeSys.Patch L.plain B :=
  GradeSys.Pad.patch (fun j => L.pad (M.mark j)) fun j =>
    (L.ratio_le (M.mark j)).trans_eq (M.share j)

/-- Safety at one window. On a diagram deduced from monicity. -/
def Safe (M : Line G H B) (w : PosReal) : Prop :=
  ∀ j, rk (L.spot (M.mark j) w) = B.wt j

theorem rk_slot (m : Marker G) (w : PosReal) :
    rk ((L.pad m).slot w) = (L.pad m).ratio := by
  simpa [(L.pad m).cap_top, X.rk_top, L.mass, -GradeSys.Pad.rk_cap]
    using (L.pad m).rk_cap (w := w) ⊤

variable {L} {M : Line G H B} {w : PosReal}

theorem Safe.ratio (h : L.Safe M w) (j : B) :
    (L.pad (M.mark j)).ratio = B.wt j := by
  apply le_antisymm
  · exact (L.ratio_le _).trans_eq (M.share j)
  rw [← L.rk_slot _ w, ← h j]
  exact rk_mono (L.le ..)

theorem Safe.slot (h : L.Safe M w) (j : B) :
    (L.pad (M.mark j)).slot w = L.spot (M.mark j) w := by
  symm
  refine eq_of_le_of_rk_ge (L.le ..) ?_
  rw [L.rk_slot, h.ratio, h j]

end Lens
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-!
## Markers traveling through the flow

`LensSeq` is used for graded assemblies in a sequence of arithmetic stages.
`Ferry` says that a flow comparing two windows is available, approximately
conveying markers individually from layouts (indexed by terminal samples)
to a target layout.
`Conveyed` is a criterion on passive cuts at both ends, indexed by paths
of samples and markers.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Filter

variable {I : Type*} {U : UFrame I}

/-- Sequence of lenses between two grade systems. -/
structure LensSeq (X S : GradeSeq U) (G : I → Type) (H : I → ℝ) where
  lens (i : I) : Lens (X.sys i) (S.sys i) (G i) (H i)

/-- An array of markers with fixed shares. -/
abbrev Route (G : I → Type) (H : I → ℝ) (B : Batch U) :=
  (i : I) → Line (G i) (H i) (B.shares i)

variable {X S : GradeSeq U} {G : I → Type} {H : I → ℝ} {B C : Batch U}

def Route.shift [∀ i, Mul (G i)] (M : Route G H B)
    (a : I → ℝ) (g : ∀ i, G i) : Route G H B :=
  fun i => (M i).shift (a i) (g i)

namespace LensSeq

variable (L : LensSeq X S G H) (M : Route G H B)

def plain : X.Hom S where
  atIndex i := (L.lens i).plain

def patch (M : Route G H B) : GradeSeq.Patch L.plain B where
  atIndex i := (L.lens i).patch (M i)

/-- Successful route at a window: almost-full and markers individually safe. -/
structure Full (w : I → PosReal) : Prop where
  safe : ∀ᶠ i in U.f, (L.lens i).Safe (M i) (w i)
  full : (L.patch M).Full w

variable {w v : I → PosReal} (F : S.Flow w v C)

/-- A flow approximately conveys all markers in successful layouts. -/
structure Ferry
    (src : (i : I) → C.shares i → Line (G i) (H i) (B.shares i))
    (tgt : Route G H B) : Prop where
  full_src (c : C.Path) : L.Full (fun i => src i (c i)) w
  full_tgt : L.Full tgt v
  gap_le : ∃ ε : I → ℝ, Tendsto ε U.f (nhds 0) ∧
    ∀ᶠ i in U.f, ∀ h, ∀ j : B.shares i,
      gap ((L.lens i).spot ((tgt i).mark j) (v i))
        ((F.atIndex i h).map ((C.shares i).vec fun s =>
          ((L.lens i).pad ((src i s).mark j)).slot (w i))) ≤
      (B.shares i).wt j * ε i

/-- Desired cuts at both ends represented by cuts exactly conveyed by the flow.
If a Ferry, this implies exact conveyance of assembled cuts. -/
def Conveyed (B : Batch U)
    (x : C.Path → B.Path → (X.win w).lat)
    (y : B.Path → (X.win v).lat) : Prop :=
  ∃ (x' : (i : I) → C.shares i → B.shares i → (X.win w).L i)
    (y' : (i : I) → B.shares i → (X.win v).L i),
    (∀ c j, (X.win w).lim (fun i => x' i (c i) (j i)) = x c j) ∧
    (∀ j, (X.win v).lim (fun i => y' i (j i)) = y j) ∧
    ∀ᶠ i in U.f, ∀ h, ∀ j : B.shares i,
      (F.atIndex i h).map ((C.shares i).vec fun s =>
        (L.lens i).plain.copy (w i) (x' i s j)) =
      (L.lens i).plain.copy (v i) (y' i j)

end LensSeq

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
