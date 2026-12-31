module

import OAI.NumberTheory.Langlands.EN.CapBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Coarse
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Overlay

/-!
# Cost of swapping the two heats

The entropy price on the matched guest measures exactly (up to tiny costs)
the drop in entropy on cooling fine noise. Distance between the two outputs
is bounded in terms of this drop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

def Game.price (g : Game s H D w T) (m : Match s) :=
  -(entropy (.fst ..) (g.guest m) + g.length)

def Pair.drop (p : Pair s) (g : Game s H D w T) :=
  entropy p.wPiece (p.splitStart g) - entropy p.wPiece (p.splitFine g)

lemma Pair.drop_nonneg (p : Pair s) (g : Game s H D w T) : 0 ≤ p.drop g :=
  sub_nonneg.mpr (chill_decay (.fst ..) ((Piece.snd ..).comp (.fst ..)) _ g.time)

private lemma arrange {I : Type} {M N N' V Z T R G : Canvas H I}
    (vz : G = V * Z) (wind : G * R * N' = G * R * N) :
    M * N' * V * (Z * (T * R)) = M * N * (T * R) * G := by
  subst G
  convert congrArg (M * T*·) wind using 1 <;> ac_rfl

namespace Pair.Fit
variable {p : Pair s} {g : Game s H D w T} (h : p.Fit g) (m : Match s)
variable [RayAPI] [Subsingleton B]

private lemma guest_tile (p : Pair s) (g : Game s H D w T) (m : Match s) :
    tile p.cat (anchor H p.A T) * tile (p.nn m) (0 : State H p.N) *
      tile (p.v m) g.Yf *
      (tile p.z (s.Z.thermal H T) * (tile p.t (anchor H _ T) * tile p.r (0 : State H p.Rix))) =
      tile id (p.lift T (g.guest m)) := by

  let := g.good.split
  let := g.good.control
  have low : LowAll (g.guest m ⊗ₑ (0 : State H p.Rix)) 0 :=
    ((g.active.fine.calib.lower.tens (s.Z.caps_thermal g.time).lowAll).push m.e).tens
      (lowAll_zero _ _)
  rw [p.tile_lift]
  refine arrange ?_ ?_
  · rw [Game.guest, tile_push]
    simp only [p.v_z]
    rfl
  · symm
    rw [← show anchor H p.N 0 = 0 by simp]
    exact (low p.fb.noise ⟨p.step m, trivial⟩).tile_shift
      (high_anchor H (Shift.reg _) le_rfl) p.sideOf (fun _ => rfl)

def fineFee (d : Budget) := overlayFee d + actFee d
omit [RayAPI] in
lemma tiny_fine : Tiny fineFee := tiny_overlay.add tiny_actFee

variable [ReadingComparisonResults]
include h

lemma fine :
    dist (p.splitFine g) (p.lift T (g.guest m)) ≤ fineFee d * T * √w := by
  have k := h.overlay m
  simp only [tile_mul] at k
  have a := fire k p.aPiece ((catPiece ..).comp (.fst ..)) (fun _ _ => Iff.rfl) T
  have b := ice a p.nPiece ((noisePiece ..).comp (.fst ..)) (by
    intro i j
    change ((p.cat i, (p.t i, p.r i)), i.2) = ((p.cat j, (p.t j, p.r j)), j.2) ↔
      (((p.cat i, p.v m i), p.z i, p.t i, p.r i) = ((p.cat j, p.v m j), p.z j, p.t j, p.r j))
    simp only [Prod.mk.injEq]
    rw [← m.e.symm.injective.eq_iff (a := i.2), p.v_z, p.v_z, Prod.mk.injEq]
    tauto) g.time

  rw [heat_comp_fst, cool_comp_fst g.time, tile_tens] at b
  rw [fineFee, add_mul, add_mul, ← close_id_iff, ← guest_tile]
  exact b.trans ((close_tile _ h.f_heat).mul_right _)

def priceFee (d : Budget) := smellFee d + d.L * fineFee d
def matchFee (d : Budget) := fineFee d + coarseFee d

omit h [RayAPI] [ReadingComparisonResults] in
lemma tiny_price : Tiny priceFee := tiny_smell.add (tiny_fine.mul_left tame_L)

omit h [RayAPI] [ReadingComparisonResults] in
lemma tiny_match : Tiny matchFee := tiny_fine.add tiny_coarse

lemma price :
    |g.price m - p.drop g| ≤ priceFee d * T * w := by
  have b :=
    calc
      |entropy p.wPiece (p.splitFine g) - entropy p.wPiece (p.lift T (g.guest m))|
          ≤ _ := abs_entropy_sub ..
      _ ≤ d.L * fineFee d * T * w :=
        (mul_comm ..).trans_le ((mul_le_mul_of_nonneg_left (h.fine m) (Real.sqrt_nonneg _)).trans
          (smoke_budget g (tiny_fine.nonneg d)))
  rw [lift, wPiece, entropy_comp_snd] at b
  rw [Game.price, drop, priceFee]
  have a := h.smell
  unfold wPiece at a ⊢
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a, b]

lemma match_heat {r : ℝ} (hr : 0 ≤ r) (small : p.drop g ≤ r * T * w) :
    dist (heat (.fst ..) (g.guest m) T) g.target ≤ (matchFee d + √(2 * r)) * T * √w := by
  have a := dist_heat_le p.wPiece (p.splitFine g) (p.lift T (g.guest m)) T
  have f := a.trans (h.fine m)
  rw [lift, wPiece, heat_comp_snd] at f
  have k : dist (heat p.wPiece (p.splitFine g) T) (p.splitCoarse g) ≤
      √(2 * r) * T * √w := by
    have := g.time
    apply le_of_sq_le_sq (chill_commute p.wPiece p.nPiece (p.splitStart g) g.time
      (fun y => chill_decay (.fst ..) ((Piece.snd ..).comp (.fst ..)) y g.time)
      |>.trans ?_) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt g.good.pos.le, Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans (by apply le_of_eq; ring)
  have b := (dist_triangle4 (p.lift T (heat (.fst ..) (g.guest m) T)) _ _ _).trans
    (add_le_add (add_le_add ((dist_comm ..).trans_le f) k) h.coarse)
  unfold lift at b
  simp [-Real.sqrt_mul] at b
  exact b.trans (by apply le_of_eq; unfold matchFee; ring)

end Pair.Fit
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
