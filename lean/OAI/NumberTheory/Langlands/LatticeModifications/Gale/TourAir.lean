module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Song.TourCourse
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# Atmosphere

Constant controlling slab mass and slit-rate growth. Other
basic bounds for the slice of a song.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {r A : ℝ}

structure Slice.Scheduled (a : Slice) : Prop where
  lo : (a.m.lg ^ 4)⁻¹ ≤ a.amp
  hi : a.amp ≤ 1
  shift : 0 ≤ a.shift

lemma Slice.Scheduled.pos {a : Slice} (h : a.Scheduled) : 0 < a.amp :=
  lt_of_lt_of_le (by positivity) h.lo

def air (p : Nat.Primes) (K : ℝ) := exp (max K 1 + logP p + 3 * logP p)

lemma air_pos (p : Nat.Primes) (K : ℝ) : 0 < air p K := exp_pos _

namespace Song

structure Booked (s : Song l) (K : ℝ) : Prop where
  ready : s.Ready
  color i : s.d.color i ≤ max K 1 + logP p
  slice : s.slice.Scheduled

variable {K : ℝ}

lemma amp_mem (x : Chip) (m : Micro) (u : m.Leaf) :
    x.leafAmp m u ∈ Set.Icc ((m.lg ^ 4)⁻¹) 1 := by
  cases u with
  | some _ => exact ⟨le_rfl, inv_le_one_of_one_le₀ (one_le_pow₀ m.lg_gt.le)⟩
  | none =>
    change m.lg ^ (-x.expo) ∈ _
    constructor
    · rw [← rpow_natCast, ← rpow_neg (by positivity)]
      exact rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num; linarith [x.expo_max])
    · exact rpow_le_one_of_one_le_of_nonpos m.lg_gt.le (neg_nonpos.mpr x.expo_pos.le)

lemma variant_le (l : S.Scope p) {t : S.clock.Color} (ht : ‖t‖ ≤ K) v i :
    (S.dial t v).color i ≤ max K 1 + logP p := by
  have bnd k : t k ≤ max K 1 :=
    (le_abs_self _).trans ((norm_le_pi_norm t k).trans (ht.trans (le_max_left ..)))
  have h k : t k ≤ max K 1 + logP p :=
    (bnd k).trans (le_add_of_nonneg_right (logP_pos p.val).le)
  have e : (S.dial t v).color = S.clock.variantColor t v := by unfold dial; split <;> rfl
  rw [e]
  by_cases he : S.clock.variantColor t v i = t i
  · exact he.trans_le (h _)
  refine (ClockData.variantColor_changed he).1.2.le.trans ?_
  unfold ClockData.upper
  split
  · exact h _
  · obtain ⟨a|b, j⟩ := i
    · exact h _
    · exact add_le_add (bnd ⟨.inr b, (0 : Fin 2)⟩) l.cap_ok

lemma row_booked [HaveKinematics] (q : l.Quake) (side) (t : S.clock.Color)
    (j : LeafJob S.chassis) (u : j.Row)
    (ho : t ∈ closure {x | Ordered p q.shape side x}) (ht : ‖t‖ ≤ K) :
    (row q side t j u).Booked K where
  ready := (l.kinematics.sorted ho _).toReady
  color := variant_le l ht _
  slice := ⟨(amp_mem j.x j.m j.l).1, (amp_mem j.x j.m j.l).2,
    (j.m.recut_bounds (S.chassis.shift_mem _ _ _)).1⟩

variable {s : Song l}

lemma Booked.stop (h : s.Booked K) (w) :
    (s.slab w).stop ≤ max K 1 + logP p + 2 * logP p := by
  let R := s.q.shape.round p s.side s.d.color s.b
  have hp := logP_pos p.val
  have hR i : R.left i ≤ max K 1 + logP p + logP p := by
    simp only [R, QuakeShape.round, Round.ofPairs]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      split
      · exact add_le_add_left (h.color _) _
      · positivity
    | cast i =>
      rw [Fin.lastCases_castSucc]
      exact (h.color _).trans (by linarith)
  rcases w with ⟨i, (_|_)⟩|_
  · exact (hR _).trans (by linarith)
  · exact (h.color _).trans (by linarith)
  · change R.left 0 + logP p ≤ _
    linarith [hR 0]

lemma Booked.mass (h : s.Booked K) (w) :
    |(s.slab w).mass| ≤ air p K := by
  have t := sub_nonneg.mp ((cover h.ready).nonneg w)
  unfold Slab.mass
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr t))]
  exact (sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr
    ((h.stop w).trans (by linarith [logP_pos p.val])))

lemma Booked.rate (h : s.Booked K) {u} (hu : u ∈ slit p) {a} (ha : s.Hit u a) :
    (s.jump a.2).rate ≤ air p K * exp (-s.slice.shift) := by
  have := ha.2.trans (h.stop a.1)
  change (p.val : ℝ) ^ a.2 ≤ _
  rw [air, ← exp_add]
  rw [← log_le_iff_le_exp (by exact zpow_pos (Nat.cast_pos.mpr p.prop.pos) _), log_zpow]
  linarith [hu.1]

end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
