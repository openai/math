module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Mosaic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound.HalfPair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.HalfOps

/-!
# Crossings

One prime lens, low to high. We split its screen into focus
pieces corresponding to pairs of pixels, by the focus law.
Mosaic operations use this splitting whenever the data are sound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage


variable {M : Mission}

structure Cross (L : Stage M) (b c : Band) where
  p : Nat.Primes

namespace Cross

variable {L : Stage M} {b c : Band} (x : Cross L b c)

abbrev d := shot .low x.p

-- Use explicit x parameters for dot notation.
abbrev lp (_ : Cross L b c) := L.pix .low b
abbrev rp (_ : Cross L b c) := L.pix .high c

abbrev Z := (L.F.lens x.d (L.X .low b) (L.X .high c)).screen
abbrev left := L.F.left x.d (L.X .low b) (L.X .high c)
abbrev right := L.F.right x.d (L.X .low b) (L.X .high c)

abbrev Tile := x.lp.pane × x.rp.pane

structure Live : Prop where
  works : L.Works
  on : x.d.On (L.X .low b) (L.X .high c)

abbrev panes : x.d.Panes (L.X .low b) (L.X .high c)
    (fun t : x.Tile => x.lp.shape t.1) (fun t => x.rp.shape t.2) :=
  x.d.panes_prod x.lp.partition x.rp.partition

abbrev Sub (t : x.Tile) :=
  (L.F.lens x.d (x.lp.shape t.1) (x.rp.shape t.2)).screen

abbrev seeL (t : x.Tile) := L.F.left x.d (x.lp.shape t.1) (x.rp.shape t.2)
abbrev seeR (t : x.Tile) := L.F.right x.d (x.lp.shape t.1) (x.rp.shape t.2)

def wt (t : x.Tile) :=
  x.d.area (x.lp.shape t.1) (x.rp.shape t.2) /
    x.d.area (L.X .low b) (L.X .high c)

/-- Pane has support, witnessed by some point and its displacement.
The converse "witness implies positive area" is neither needed nor assumed. -/
def Touch (t : x.Tile) : Prop :=
  ∃ u v, (x.lp.shape t.1).thick u ≠ 0 ∧ (x.rp.shape t.2).thick v ≠ 0 ∧ Joins L.K x.d u v

variable {x}

def Live.focus (h : x.Live) (t : x.Tile) : Beam x.Z (x.Sub t) :=
  h.works.sound.toHasFocus.focus h.on (x.panes.left t) (x.panes.right t)

lemma Live.split (h : x.Live) :
    Split x.Z x.Sub h.focus x.wt :=
  h.works.sound.focus_split h.on x.panes

open Classical in
def mosaic (x : Cross L b c) : Mosaic x.Z x.Tile :=
  if h : x.Live then Mosaic.ofSplit h.split else Mosaic.fallback (Classical.ofNonempty)

namespace Live

variable (h : x.Live)
include h

lemma touch (t : x.Tile) (r : (x.Sub t).rank = 1) : x.Touch t :=
  h.works.law.witness _ _ _ ((h.works.sound.lens_rank (x.panes.onPane h.on t)).mp r)

variable {A B C : Alphabet}

lemma pick (z : x.Tile → x.Z.Flag A) (t : x.Tile) :
    (h.focus t).flag (x.mosaic.pick z) = (h.focus t).flag (z t) := by
  rw [mosaic, dite_eq_left h]
  exact Mosaic.flag_pick_ofSplit ..

lemma left (z : (L.slot .low b).Flag A) (t : x.Tile) :
    (h.focus t).flag (x.left.flag z) =
      (x.seeL t).flag ((x.lp.proj L.F t.1).flag z) :=
  h.works.sound.toHasFocus.focus_flag_left h.on (x.panes.left t) (x.panes.right t) _

lemma right (z : (L.slot .high c).Flag A) (t : x.Tile) :
    (h.focus t).flag (x.right.flag z) =
      (x.seeR t).flag ((x.rp.proj L.F t.2).flag z) :=
  h.works.sound.toHasFocus.focus_flag_right h.on (x.panes.left t) (x.panes.right t) _

lemma dist_le {z w : x.Z.Flag A} {r : ℝ} (hr : 0 ≤ r)
    (e : ∀ t, x.Touch t → dist ((h.focus t).flag z) ((h.focus t).flag w) ≤ r) :
    dist z w ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [h.split.dist_sq_eq]
  calc
    _ ≤ ∑ t, x.wt t * (x.Sub t).rank * r ^ 2 := by
      apply Finset.sum_le_sum; intro t _
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (h.split.nonneg _)
      rcases (x.Sub t).rank_spec with g|g
      · rw [(x.Sub t).trivial_flag ((h.focus t).flag z) g,
          (x.Sub t).trivial_flag ((h.focus t).flag w) g, g]; simp
      · rw [g, one_mul]; exact pow_le_pow_left₀ dist_nonneg (e t (h.touch t g)) _
    _ ≤ r ^ 2 := by
      rw [← Finset.sum_mul, ← h.split.rank_eq]
      exact mul_le_of_le_one_left (sq_nonneg _) x.Z.rank_le_one

lemma eq {z w : x.Z.Flag A} (e : ∀ t, x.Touch t → (h.focus t).flag z = (h.focus t).flag w) :
    z = w := by
  rw [← dist_le_zero]; exact h.dist_le le_rfl (fun t ht => dist_le_zero.mpr (e t ht))

lemma pairing_eq (z w : x.Z.Flag A) :
    pairing z w = ∑ t, x.wt t * pairing ((h.focus t).flag z) ((h.focus t).flag w) := by
  simp only [Score2.pairing_eq]; exact h.split.pair_eq z w

lemma sign_half (branch : x.Tile → Bool) (w : Bool → (L.slot .high c).Flag A) :
    pairing (x.left.flag (L.F.signHalf _)) (x.mosaic.mix branch (fun k => x.right.flag (w k))) = 0 := by
  rw [h.pairing_eq]; apply Finset.sum_eq_zero
  intro t _
  rw [h.left, Mosaic.mix, h.pick, h.right]
  have sign : (x.lp.proj L.F t.1).flag (L.F.signHalf (A := A) _) = L.F.signHalf _ :=
    h.works.sound.toSlotLaw.res_signHalf (x.panes.left t)
  rw [sign, Score2.pairing_eq, h.works.sound.lens_pair_signHalf (x.panes.onPane h.on t), mul_zero]

lemma nonneg (branch : x.Tile → Bool)
    {f : Port A C} {g : Port B C} (ap : f.Apart g)
    (z : Bool → (L.slot .low b).Flag A) (hz : ∀ k, L.F.Centered (z k))
    (w : (L.slot .low b).Flag B) :
    0 ≤ pairing (x.mosaic.mix branch (fun k => x.left.flag ((L.slot .low b).run f (z k))))
      (x.left.flag ((L.slot .low b).run g w)) := by
  rw [h.pairing_eq]
  apply Finset.sum_nonneg; intro t _
  apply mul_nonneg (h.split.nonneg _)
  rw [Mosaic.mix, h.pick, h.left, h.left, Beam.flag_run,
    (x.lp.proj L.F t.1).flag_run g, Score2.pairing_eq]
  exact h.works.sound.lens_pair_nonneg (x.panes.onPane h.on t) ap
    ((hz _).res h.works.sound.toSlotLaw (x.panes.left t)) _

end Live
end Cross

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
