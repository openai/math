module

public import OAI.NumberTheory.Langlands.TimeGroup.Back
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrTurn
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Tile

/-!
# Translated correlations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {B : Base} [B.R.NeutralTensor]

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {A : B.R.N} {Y : NC A}

theorem Member.weaken (h : Member B.D A Y) (hd : IsCover B D) :
    Member D A Y :=
  hd.extends_scalar.1 (X := A) h

theorem Member.turn_scalar (h : Member B.D A Y) (hd : IsCover B D) (z : TimeGroup G) :
    turn D A z Y = turn B.D A (TimeGroup.scalar z) Y :=
  (SubRightAct.eval_eq_of_le (X := A) hd.extends_scalar z h).symm

end

namespace Stage

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {C : B.R.N} (s : Stage B D C)

def film (z : TimeGroup G) (E : Set G) : NC C :=
  turn D C z (s.cell E)

def corr (t : ℝ) (A : B.R.N) (Y : NC A) : NC (A ⊗ₒ C) :=
  turn D _ (tauBack t) (s.tag A (turn D A (tauBack t)⁻¹ Y))

variable (z : TimeGroup G) {E F : Set G}

theorem film_size (he : MeasurableSet E) : rk (s.film z E) = vol E :=
  ((s.member _).rk_turn _).trans (s.size he)

theorem film_empty : s.film z ∅ = ⊥ := by rw [film, s.empty, turn_bot]

theorem film_all : s.film z univ = ⊤ := by rw [film, s.all, turn_top]

theorem film_union (he : MeasurableSet E) (hf : MeasurableSet F) :
    s.film z (E ∪ F) = s.film z E ⊔ s.film z F := by
  unfold film
  rw [s.union he hf, (s.member _).turn_sup (s.member _)]

theorem film_inter (he : MeasurableSet E) (hf : MeasurableSet F) :
    s.film z (E ∩ F) = s.film z E ⊓ s.film z F := by
  unfold film
  rw [s.inter he hf, (s.member _).turn_inf (s.member _)]

theorem film_mem (E) : Member D C (s.film z E) :=
  (s.member _).move _

variable (t : ℝ) {A : B.R.N} {Y : NC A}

theorem scalar (h : Member D A Y) :
    Member B.D _ (s.corr t A Y) := by
  have hs := s.tag_scalar (h.move (tauBack t)⁻¹)
  rw [corr, hs.turn_scalar s.cover]
  exact hs.move _

theorem size_corr (h : Member D A Y) (he : MeasurableSet E) :
    rk (turn D _ z (s.corr t A Y) ⊓ wr A C (s.film (tauBack t * z) E))
      = vol E * rk Y := by
  have hy := h.move (tauBack t)⁻¹
  have hs := (s.tag_scalar hy).weaken s.cover
  have hm := (s.member E).wr_mem A
  rw [corr, ← turn_mul, film, ← (s.member E).turn_wr, ← hs.turn_inf hm,
    (hs.inf hm).rk_turn, s.tag_size hy he, h.rk_turn]

theorem slice (h : Member D A Y) (he : MeasurableSet E) (k : G) {ε}
    (near : ∀ u ∈ E, dist (turn D A (kLift u) Y) (turn D A (kLift k) Y) ≤ ε) :
    dist (turn D _ z (s.corr t A Y) ⊓ wr A C (s.film (tauBack t * z) E))
      (tile A C (turn D A (kLift k * z) Y) (s.film (tauBack t * z) E))
      ≤ vol E * ε := by
  have hy := h.move (tauBack t)⁻¹
  have hs := (s.tag_scalar hy).weaken s.cover
  have hm := (s.member E).wr_mem A
  have eq (u : G) :
      turn D A (kLift u) (turn D A (tauBack t)⁻¹ Y) =
        turn D A (tauBack t)⁻¹ (turn D A (kLift u) Y) := by
    rw [← turn_mul, ← (commute_tauBack _ _).inv_right.eq, turn_mul]
  have shift : turn D A (kLift k * z) Y =
      turn D A (tauBack t * z) (turn D A (kLift k) (turn D A (tauBack t)⁻¹ Y)) := by
    rw [eq, ← turn_mul D _ (tauBack t)⁻¹, inv_mul_cancel_left, turn_mul]
  rw [shift, corr, ← turn_mul, film, ← (s.member E).turn_wr, ← hs.turn_inf hm,
    ← (hy.move _).turn_tile (s.member E),
    (hs.inf hm).dist_eq ((hy.move _).tile_mem (s.member E))]
  apply s.tag_slice k hy he
  intro u hu
  rw [eq, eq, (h.move _).dist_eq (h.move _)]
  exact near u hu

theorem mem_corr (h : Member D A Y) : Member D _ (s.corr t A Y) :=
  (s.scalar t h).weaken s.cover

def strip (t : ℝ) (A : B.R.N) (Y : NC A) (E : Set G) :=
  s.corr t A Y ⊓ wr A C (s.film (tauBack t) E)

theorem size_strip (h : Member D A Y) (he : MeasurableSet E) :
    rk (s.strip t A Y E) = vol E * rk Y := by
  simpa only [strip, mul_one, (s.mem_corr t h).one] using s.size_corr 1 t h he

theorem error (h : Member D A Y) (he : MeasurableSet E) (k : G) {ε}
    (near : ∀ u ∈ E, dist (turn D A (kLift u) Y) (turn D A (kLift k) Y) ≤ ε) :
    dist (s.strip t A Y E)
      (tile A C (turn D A (kLift k) Y) (s.film (tauBack t) E))
      ≤ vol E * ε := by
  simpa only [strip, mul_one, (s.mem_corr t h).one] using s.slice 1 t h he k near

theorem strip_all (Y : NC A) : s.strip t A Y univ = s.corr t A Y := by
  rw [strip, s.film_all, wr_top, inf_top_eq]

theorem rank_corr (h : Member D A Y) : rk (s.corr t A Y) = rk Y := by
  rw [← s.strip_all, s.size_strip t h MeasurableSet.univ]; simp [vol]

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
