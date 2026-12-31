module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FloorCarry
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Changes of box

Passage from one box to another. The finer box has the letters of
the coarser one, some tile letters (to be hot) and some
offset letters (to be cold). For example refinement of the grid within
each bin gives offset letters. Grouping bins into blocks gives tile
letters. The more general definition lets us also make small linear
coordinate changes.

`IsFine` below is the criterion we will use. Position comparisons
are in blur units. `ε` will run from 0 to 1 with some absolute
constants in the criterion. Four features:
* Position in the finer box modulo finer width is that in the
  coarser box up to a translation depending only on tile, with small
  error.
* Widths on an axis can differ only if coarse width is large.
* On an axis of insufficient depth we ask for an exact position
  comparison with integer translation.
* One-sided entropy cost bound: the joint information content of
  tile and coarse bins does not exceed that of fine bins by too much.

We will couple the two thermal averages via the projection to the
coarser letter, adjusted by the fractional part of that translation,
itself rounded; see `Alignment`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

variable {ι : Type} [Finite ι]

structure Levels (b b' : Box ι) where
  tile : Lab finiteKit
  offset : Lab finiteKit
  e : Gate b'.noise.lab (b.noise.lab.prod (tile.prod offset))

namespace Levels

variable {b b' : Box ι} (c : Levels b b')

abbrev k (x : b'.Noise) : b.Noise := (c.e x).1
abbrev t (x : b'.Noise) : c.tile := (c.e x).2.1


structure IsFine (ε : ℝ) : Prop where
  width (i) : (b i).w = (b' i).w ∨ 1 ≤ 16 * ε * (b i).w
  info : Real.log (Nat.card b.Bin) + Real.log (Nat.card c.tile) ≤
    Real.log (Nat.card b'.Bin) + Nat.card ι * (16 * ε)
  position (i) : ∃ v : c.tile → ℝ, ∀ x : b'.Noise, ∃ d : ℝ, |d| ≤ 16 * ε ∧
    (16 * ε < (b i).pitch → d = 0 ∧ v (c.t x) ∈ ticks 1) ∧
    (b' i).At (x i) ((b i).pt (c.k x i) + v (c.t x) + d)

structure Alignment (ε : ℝ) where
  s : c.tile → b.Noise
  frac : c.tile → ι → ℝ
  int : c.tile → ι → ℝ
  err : b'.Noise → ι → ℝ
  frac_le t i : |frac t i| ≤ 1
  tick t i : int t i ∈ ticks 1
  at_frac t i : (b i).At (s t i) (frac t i)
  err_le x i : |err x i| ≤ 32 * ε
  exact' x i : 16 * ε < (b i).pitch → err x i = 0
  position x i : (b' i).At (x i)
    ((b i).pt (c.k x i) + frac (c.t x) i + int (c.t x) i + err x i)

variable {c} {ε : ℝ}

lemma IsFine.align (h : c.IsFine ε) : Nonempty (c.Alignment ε) := by
  choose v hp using h.position
  choose d hle hex hpos using hp

  let u t i := snap (b i).pitch (v i t)
  have hu t i := sub_snap (b i).pitch_pos (v i t)
  let z t i := snap 1 (u t i)
  have hz t i : z t i ∈ ticks 1 := snap_mem ..
  let f t i := u t i - z t i
  have exs t i : ∃ n, (b i).At n (f t i) :=
    (b i).exists_at ((ticks _).sub_mem (snap_mem ..)
      (ticks_le ((b i).blur_tick 1) (hz _ _)))
  choose s hs using exs
  let err x i := d i x + (v i (c.t x) - u (c.t x) i)
  have exact' x i (hlt : 16 * ε < (b i).pitch) : err x i = 0 := by
    obtain ⟨de, ht⟩ := hex i x hlt
    have uu : u (c.t x) i = v i (c.t x) :=
      snap_eq (ticks_le ((b i).blur_tick 1) ht)
        (by rw [sub_self]; exact ⟨le_rfl, (b i).pitch_pos⟩)
    unfold err; rw [uu, sub_self, de, add_zero]
  refine ⟨s, f, z, err, ?_, hz, hs, ?_, exact', ?_⟩
  · intro t i
    have hf : f t i ∈ Set.Ico 0 1 := sub_snap zero_lt_one (u t i)
    simpa [abs_of_nonneg hf.1] using hf.2.le
  · intro x i
    rcases lt_or_ge (16 * ε) (b i).pitch with g|g
    · rw [exact' _ _ g, abs_zero]
      linarith [(abs_nonneg _).trans (hle i x)]

    · have hrem : |v i (c.t x) - u (c.t x) i| ≤ 16 * ε :=
        (abs_of_nonneg (hu _ _).1).trans_le ((hu _ _).2.le.trans g)
      exact (abs_add_le ..).trans ((add_le_add (hle i x) hrem).trans (by linarith))
  · intro x i
    convert hpos i x using 1
    unfold f err
    ring

variable (a : c.Alignment ε)

/-- Align coordinates by translating the coarse one. -/
def Alignment.slide :
    Gate (b.noise.lab.prod (c.tile.prod c.offset)) (b.noise.lab.prod (c.tile.prod c.offset)) :=
  ((Shift.reg b.noise).onFst _).byMap
    ⟨fun x => a.s x.2.1, trivial⟩ (fun _ _ => rfl)

lemma Alignment.slide_apply (x) :
    a.slide x = (x.1 + a.s x.2.1, x.2) := rfl

def Alignment.piece : Piece b'.noise.lab b.noise.lab :=
  ⟨_, c.e.trans a.slide⟩

lemma Alignment.piece_apply (x) :
    a.piece x = c.k x + a.s (c.t x) := rfl

end Levels
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
