module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Telescope
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Decay

/-!
# Exponential accuracy for length
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rate

variable [Digit] {ι : Type} [Finite ι]

def price (ι : Type) [Finite ι] (n : ℕ) :=
  1 + width (box ι (2*n+1))

lemma price_nn (n : ℕ) : 0 ≤ price ι n :=
  add_nonneg zero_le_one (width_nonneg _)

lemma price_decay {f : ℕ → ℝ} (h : Bond.Decays f) :
    Bond.Decays (fun n => price ι n * f n) := by
  refine (h.add (((h.linear_mul.const_mul 2).add h).const_mul
    (Nat.card ι * 2 * Real.log Digit.val))).congr fun n => ?_
  rw [price, box, width_radial]
  push_cast
  ring

section
variable [AmbientSpace.AmbientFacts] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
variable {a : Bond} {S : ℝ} {n : ℕ} {x : StateSpace A t ι}

open AmbientSpace (embed stage dist_embed)

lemma compare {x y : AmbientSpace A t ι}
    (hx : x ∈ stage A t (radial (2*n+1))) (hy : y ∈ stage A t (radial (2*n+1))) :
    dist x.length y.length ≤ price ι n * dist x y := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [Real.dist_eq, AmbientSpace.length_embed_sub, dist_embed, ← Real.dist_eq]
  refine ((A.lipschitz_length _).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  change √(width (box ι (2*n+1))) ≤ _
  refine Real.sqrt_le_iff.mpr ⟨price_nn _, ?_⟩
  unfold price
  nlinarith [width_nonneg (box ι (2*n+1))]

variable [CloseLaw]

lemma nearby (b : Bond) (hx : x.Close a S) (hn : a.Ready S n)
    {B : DigitBand ι} (l : radial n ≤ B) (r : B ≤ radial (2*n+1))
    {y : A (Labels B)} (d : dist x.val (embed t y) ≤ 2 * a.fee n + b.fee n) :
    dist (B.len t y) ((radial n).len t (x.rho n))
      ≤ price ι n * (4 * a.fee n + b.fee n) := by
  have z := DigitBand.radial_zero (ι := ι) n
  rw [← AmbientSpace.length_embed z.1 z.2, ← AmbientSpace.length_embed (z.mono l).1 (z.mono l).2]
  refine (compare (AmbientSpace.stage_mono r ⟨_,rfl⟩) (AmbientSpace.stage_mono (l.trans r) ⟨_,rfl⟩)).trans
    (mul_le_mul_of_nonneg_left ?_ (price_nn _))
  exact (dist_triangle_left _ _ x.val).trans
    ((add_le_add d (close_dist hx hn le_rfl)).trans (by linarith))

end

variable [AmbientSpace.AmbientFacts] [CloseLaw]

lemma length_rate (a b : Bond) :
    ∃ c : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {S : ℝ}
        {x : StateSpace A t ι}, x.Close a S → ∀ {n}, c.Ready S n →
      ∀ {B}, radial n ≤ B → B ≤ radial (2*n) →
        |B.len t (x.restrict B) - x.length| ≤ c.fee n ∧
        ∀ y : A (Labels B), dist x.val (AmbientSpace.embed t y) ≤ b.fee n →
          |B.len t y - x.length| ≤ c.fee n := by
  obtain ⟨c,k,p⟩ := (a.later_than.and
    (price_decay (ι := ι) ((a.decay_fee.const_mul 4).add b.decay_fee)).major).exists
  refine ⟨c + c.telescope, fun {A} _ _ {t S x} hx => ?_⟩
  have step (n) (hn : c.Ready S n) :
      dist ((radial (n+1)).len t (x.rho (n+1))) ((radial n).len t (x.rho n)) ≤ c.fee n :=
    have l := radial_mono (ι := ι) (Nat.le_succ n)
    (nearby b hx (k hn) l (radial_mono (by omega))
      ((close_dist hx (k hn) l).trans (le_add_of_nonneg_right (b.fee_nonneg _)))).trans (p n)
  intro n g B l r
  have hn := (Bond.ready_add.mp g).1
  have d : dist x.length ((radial n).len t (x.rho n)) ≤ c.telescope.fee n :=
    (Bond.tendsto_of_step step).2 hn
  have f (y) (hy : dist x.val (AmbientSpace.embed t y) ≤ 2 * a.fee n + b.fee n) :
      |B.len t y - x.length| ≤ (c + c.telescope).fee n :=
    (dist_triangle_right ..).trans ((add_le_add
      ((nearby b hx (k hn) l (r.trans (radial_mono (by omega))) hy).trans (p n)) d).trans
        (Bond.fee_add ..))
  exact ⟨f _ ((close_dist hx (k hn) l).trans (le_add_of_nonneg_right (b.fee_nonneg _))),
    fun y h => f y (h.trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (a.fee_nonneg _))))⟩

end Rate

theorem UniformLengthLaw.of_prerequisites [AmbientSpace.AmbientFacts] [CloseLaw] : UniformLengthLaw where
  length_rate := Rate.length_rate

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
