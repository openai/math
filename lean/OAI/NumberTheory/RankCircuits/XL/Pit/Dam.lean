module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Water
public import OAI.NumberTheory.RankCircuits.XL.Pit.Trellis

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Water

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    (I : Water p R)

structure Across (a : G p → R) : Prop where
  cont : Continuous a
  start (g) : a g ∈ I 6
  law (g h) : diff 1 a g h ∈ I 9

variable {I} {a b : G p → R} [IsTopologicalRing R]

lemma Across.sub (ha : I.Across a) (hb : I.Across b) : I.Across (a-b) where
  cont := ha.cont.sub hb.cont
  start _ := sub_mem (ha.start _) (hb.start _)
  law g h := by rw [diff_sub]; exact sub_mem (ha.law ..) (hb.law ..)

lemma Across.neg (ha : I.Across a) : I.Across (-a) where
  cont := ha.cont.neg
  start _ := neg_mem (ha.start _)
  law g h := by
    convert neg_mem (ha.law g h) using 1
    simp only [diff_one,Pi.neg_apply]
    abel

variable {n : ℕ} {v : G p → R}

private lemma weave (ha : I.Across a)
    (cv : Continuous v) (hv : ∀ g, v g ∈ I n) (pin : v (tau p) = 0)
    (law : ∀ g h, diff (χ p) v g h ∈ I (n+6))
    (s : Sight (I (n+6)) (I (n+9))) :
    Woven fun g h => s.see (v g * a h) := by
  constructor
  · intro j
    refine s.tip 1 1 (fun _ => map_one _)
      (fun h => v j * a h) (continuous_const.mul ha.cont)
      (fun _ => I.mul (hv _) (ha.start _)) (fun g h => ?_) (fun e => (e rfl).elim)
    rw [diff_one, ← mul_sub, ← mul_sub, ← diff_one]
    exact I.mul (hv _) (ha.law ..)
  · intro j
    refine s.tip (ω p) (χ p) red_χ
      (fun g => v g * a j) (cv.mul continuous_const)
      (fun _ => I.mul (hv _) (ha.start _)) (fun g h => ?_) ?_
    · rw [diff, ← smul_mul_assoc, ← sub_mul, ← sub_mul, ← diff]
      exact I.prod (law ..) (ha.start _)
    · intro _
      rw [pin,zero_mul]
      exact zero_mem _

variable [T2Space R] [ContinuousSMul ℤ_[p] R]

lemma dam (L : Lock p) (ha : I.Across a) (hb : I.Across b)
    (cv : Continuous v) (hv : ∀ g, v g ∈ I n) (pin : v (tau p) = 0)
    (approx : ∀ g h, diff (χ p) v g h - (v g * a h + χ p g • (v h * b g)) ∈ I (n+9)) :
    ∑ i, v (L.high i) * (a (L.flat i) - b (L.flat i)) ∈ I (n+9) := by
  have va (g h) := I.mul (hv g) (ha.start h)
  have vb (g h) := I.mul (hv g) (hb.start h)
  have terms (g h) := add_mem (va g h) (I.sm (χ p g) (vb h g))
  have law (g h) : diff (χ p) v g h ∈ I (n+6) := by
    have := add_mem (I.down (approx g h) (show n+6 ≤ _ by omega)) (terms g h)
    rwa [sub_add_cancel] at this
  simp only [mul_sub]
  have d (i) := sub_mem (va (L.high i) (L.flat i)) (vb (L.high i) (L.flat i))
  refine I.detect ((I _).sum_mem (fun i _ => d i)) (by omega) (fun s => ?_)
  have z := L.kills_diff (I n) (I.fg _) (I.span le_rfl) s cv hv
    (by rw [pin]; exact zero_mem _) law
  have e : (fun g h => s.see (diff (χ p) v g h)) =
      (fun g h => s.see (v g * a h)) + flipSheet (fun g h => s.see (v g * b h)) := by
    funext g h
    rw [s.eq (law ..) (terms ..) (approx ..),
      s.add (va ..) (I.sm _ (vb ..)),s.scale _ (vb ..)]
    rfl
  rw [e,map_add,L.read (weave ha cv hv pin law s),L.read_flip (weave hb cv hv pin law s),
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at z
  rw [Lock.see_two s d]
  exact (Finset.sum_congr rfl (fun _ _ => s.sub (va ..) (vb ..))).trans z

end Water
end OAI.NumberTheory.RankCircuits.XL.Pit
