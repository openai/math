module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Covers
import OAI.NumberTheory.Langlands.LatticeModifications.Clone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Gridding horizontally

Synchronization across a change of algebra satisfying `Graded.Covers`:
clone the ingredients of a frame, and all its arrows are cloned.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Probe _root_.CategoryTheory

variable {B : Bench} {R R' : Graded B.N Grade} {S : Tokens}

namespace Rack.Frame

variable {J : Type}

@[instance_reducible]
def clone (F : Frame R J) (R' : Graded B.N Grade) : Frame R' J :=
  ⟨F.ped, F.word, fun w => (F.grab w).clone R'⟩

def Inside (F : Frame R J) (S : Tokens) : Prop :=
  ∀ j, F.word j ⊆ S

namespace Inside

variable {F : Frame R J} (h : F.Inside S)
include h

theorem pos (w) : Housed S (F.pos w).g :=
  .deg (Finset.biUnion_subset.mpr (fun j _ => h j))

variable (u : R.Covers R' S)
include u

theorem grab (w) : (F.grab w).Twin ((F.clone R').grab w) :=
  Car.twin_clone _ (u.obj (h.pos w))

theorem take (w) {g} (hg : Housed S g) :
    (F.take w g).Twin ((F.clone R').take w g) := by
  unfold Frame.take
  by_cases e : deg (w.biUnion F.word) = g
  · rw [dite_eq_left e]
    rw [dite_eq_left (show deg (w.biUnion (F.clone R').word) = g from e)]
    exact (h.grab u w).regrade e
  · rw [dite_eq_right e]
    rw [dite_eq_right (show ¬ deg (w.biUnion (F.clone R').word) = g from e)]
    exact .zero (u.obj hg)

theorem walk [DecidableEq J] (w v) : (F.walk w v).Twin ((F.clone R').walk w v) :=
  h.take u _ ((h.pos v).sub (h.pos w))

end Inside
end Rack.Frame

namespace Grid.Frame

variable {n : ℕ}

@[instance_reducible]
def clone (F : Frame R n) (R' : Graded B.N Grade) : Frame R' n :=
  ⟨F.k, F.rack.clone R', F.anchor, F.aux⟩

structure Inside (F : Frame R n) (S : Tokens) : Prop where
  rack : F.rack.Inside S
  anchor : F.anchor ⊆ S

namespace Inside

variable {F : Frame R n} (h : F.Inside S)
include h

theorem pkt (t) : (F.pkt t).Housed S :=
  fun i => (Housed.deg h.anchor).add (h.rack.pos (Box.keys n _ t i))

theorem path (u : R.Covers R' S) (t s v) :
    (F.path t s v).Twin ((F.clone R').path t s v) := by
  intro i j
  change Car.Twin (F.path t s v i j) ((F.clone R').path t s v i j)
  unfold Frame.path
  dsimp only [Frame.clone]
  split_ifs
  · exact (h.rack.walk u (Box.keys n _ t i) (Box.keys n _ s j)).wl F.peg
  · exact .zero (u.obj ((h.pkt s j).sub (h.pkt t i)))

end Inside
end Grid.Frame

variable {σ : Type} {d : σ → ℕ}

namespace Atlas.Frame

@[instance_reducible]
def clone (F : Frame R d) (R' : Graded B.N Grade) : Frame R' d :=
  ⟨F.origin, fun a => (F.axis a).clone R'⟩

structure Inside (F : Frame R d) (S : Tokens) : Prop where
  origin : F.origin.Housed S
  axis (a) : (F.axis a).Inside S

namespace Inside

variable {F : Frame R d} (h : F.Inside S)
include h

theorem pktList (l x) : (F.pktList l x).Housed S := by
  induction l with
  | nil => exact h.origin
  | cons a _ ih => exact ih.mul ((h.axis a).pkt _)

variable (u : R.Covers R' S) {x y : σ → ℚ}

include u in
theorem crossList (m : Monom d x y) (l) :
    (F.crossList m l).Twin ((F.clone R').crossList m l) := by
  induction l with
  | nil => rw [Frame.crossList, Frame.crossList]; exact .id _ u h.origin
  | cons a l ih =>
    rw [Frame.crossList, Frame.crossList]
    have f := (h.axis a).path u (x a) (y a) (m.pow a)
    have px := h.pktList l x
    have py := h.pktList l y
    have qx := (h.axis a).pkt (x a)
    have qy := (h.axis a).pkt (y a)
    exact (ih.wr u px py qx).seq (f.wl u qx qy py) u (px.mul qx) (py.mul qx) (py.mul qy)

variable [Finite σ]

theorem pkt (x) : (F.pkt x).Housed S := h.pktList _ x

include u

theorem cross (m : Monom d x y) :
    (F.cross m).Twin ((F.clone R').cross m) :=
  h.crossList u m _

theorem arrow (f : bundle d x ⟶ bundle d y) :
    (F.arrow f).Twin ((F.clone R').arrow f) := by
  induction f using Line.induction with
  | zero => rw [map_zero, map_zero]; exact .zero u (h.pkt x) (h.pkt y)
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | smul c _ a => rw [map_smul, map_smul]; exact a.smul c
  | edge m => rw [arrow_edge, arrow_edge]; exact h.cross u m

end Inside
end Atlas.Frame

open Filter

variable {I D ι : Type} {M : Machine I} {n : ℕ}

theorem Grid.frame_inside (g : Grid M n) {i} (h₁ : g.all i ⊆ S) (h₂ : g.anchor i ⊆ S)
    (j : M.Mask i) : (g.frame i j).Inside S where
  anchor := h₂
  rack k :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem
      (g.rack i).word (Finset.mem_univ k)) h₁

theorem Grid.Licit.inside {L : Loom M D ι} {g : Grid M n} {θ r} (h : g.Licit L θ r) :
    ∀ᶠ i in L.st.U.f, ∀ j, (g.frame i j).Inside (L.st.K i).tokens := by
  filter_upwards [h.usage.valid, h.anchor.valid] with i h₁ h₂
  exact g.frame_inside h₁ h₂

theorem Atlas.Licit.inside [Finite σ] [AddCommGroup D] {A : Atlas M d}
    {e : Edict M D ι} {o θ r} (h : A.Licit e o θ r) :
    ∀ᶠ i in e.st.U.f, ∀ j, (A.frame i j).Inside (e.st.K i).tokens := by
  have clean : A.origin.Clean e.st.U := h.origin.toClear.clean
  filter_upwards [eventually_all.mpr (fun a => (h.axis a).inside), clean,
    h.origin.usage.valid] with i ha hc hv j
  refine ⟨?_, fun a => ha a j⟩
  change (A.origin i).Housed _
  intro k
  rw [← hc k]
  exact Housed.deg (Finset.Subset.trans (A.origin.subset_use i k) hv)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
