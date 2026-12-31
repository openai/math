module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Center

/-!
# Cuts and outside-center support
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (x y : Step n E)
  {A : CommAlgCat.{0} k} [PerfectRing A p]

local notation "Paths" => pair p k [x, y] [y, x]
local notation "Host" => host p k x y

/-- Ink starting side for the section cutting the t wing. -/
def fromSide (t : Bool) : Bool := bif y.down then !t else t

private def inkDeg (u : Bool) : ℤ := if x.down = u then 1 else 0

variable {p k x y}

/-- The entry pens are given by the stem x-edge. -/
lemma entry (t : Bool) (a : Paths A) :
    (pair.pen p k x y t true).atPt a = atL (input p k x y t) ((stem ..).app a) := by
  rw [input, atL_comp, ← comp_app, stem_slot]
  rfl

lemma exit_pen (t : Bool) (a : Paths A) :
    (pair.pen p k x y t false).atPt a = atL (stepOut p k x y t) a := rfl

section

variable [Finite E]

private lemma ink_vanish (t : Bool) (a : Paths A) :
    (pair.blot p k x y t).eval a = 0 ↔
      shrinkBy (inkDeg x t) ((pair.pen p k x y t y.down).atPt a) ≤
        (pair.pen p k x y (!t) (!y.down)).atPt a := by
  let H := (pair.pen p k x y t y.down).atPt a
  let L := (pair.pen p k x y (!t) (!y.down)).atPt a
  have zero (v : H.sub) :
      (pair.dab p k x y t).app a (pair.writePage t a v) = 0 ↔
      Lat.scale (inkDeg x t) v.val ∈ L.sub := by
    have s : Lat.scale (inkDeg x t) v.val = pair.ink p x t • v.val := by
      unfold inkDeg pair.ink
      split
      · rw [Lat.scale_one, Nat.cast_smul_eq_nsmul]
      · rw [Lat.scale_zero, one_smul]
        rfl
    rw [pair.dab_writePage, s]
    exact (pair.pen_down ..).proj_eq_zero _ _
  rw [Lat.shrink_le]
  change (pair.dab p k x y t).appL a = 0 ↔ _
  constructor
  · intro h x hx
    exact (zero ⟨x, hx⟩).mp (DFunLike.congr_fun h _)
  · intro h
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (pair.pen p k x y t y.down).surj_proj _ _ _ z
    exact (zero v).mpr (h _ v.2)

lemma cut (t : Bool) (a : Paths A) :
    (pair.blot p k x y (fromSide y t)).eval a = 0 ↔
      a ∈ Set.range (showWing p k x y t).app := by
  rw [ink_vanish, wing_range, boundary_at, fromSide]
  cases ey : y.down
  · have e : offset x y t = -(inkDeg x t) := by
      unfold offset direct delta inkDeg
      rw [ey]
      cases x.down <;> cases t <;> rfl
    rw [e, shrinkBy_le_iff, Bool.not_false, Bool.cond_false, entry, exit_pen]
    rfl
  · have e : offset x y t = inkDeg x (!t) := by
      unfold offset direct delta inkDeg
      rw [ey]
      cases x.down <;> cases t <;> rfl
    rw [e, Bool.cond_true, Bool.not_not, Bool.not_true, entry, exit_pen]
    rfl

end

/-- Over perfect fields, off center there is a unique path partner,
and the pair lies on the opposite wing. -/
lemma outside (hy : y.rank = 1) (t : Bool)
    (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (u : Host t (CommAlgCat.of k K)) (out : u ∉ Set.range (inc p k x y t).app) :
    ∃ a : Paths (CommAlgCat.of k K), (enter p k x y t).app a = u ∧
      a ∈ Set.range (showWing p k x y (!t)).app ∧
      ∀ b, (enter p k x y t).app b = u → b = a := by
  have c : ¬ (central ..).mem u := fun h => out ⟨⟨u, h⟩, rfl⟩
  rw [central_mem, boundary_at] at c
  obtain ⟨N, s, r, w, un⟩ := Band.away (K := K) (input_band _) (host_span hy u) c
  obtain ⟨a, rfl, rfl⟩ := paths_exists hy u N s r
  refine ⟨a, rfl, ?_, fun b e => paths_ext e (un _ ?_ ?_)⟩
  · rwa [wing_range, boundary_at, Bool.not_not, ← root_enter a t]
  · rw [← e, root_enter]
    exact out_span hy _
  · rw [← e, choice_enter]
    exact out_band _

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
