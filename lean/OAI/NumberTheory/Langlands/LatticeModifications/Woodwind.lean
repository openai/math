module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Show.Treble

import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Charging a slope by one worker
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Real EN Rates FieldSetup

section

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable (x : Chip) {m : Micro} {l : m.Leaf}
variable (b b' : ∀ r : h.Row m l, R.Family G (m.equip (h.Axis m l r)))

lemma Rates.stage_interp {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    stage x (fun r => interp (b r) (b' r) t) =
      interp (stage x b) (stage x b') t := by
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  apply eq_interp ht0 ht.2
  · apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_stage,mul_pow,dist_stage,Finset.mul_sum]
    apply le_of_eq
    exact Finset.sum_congr rfl (fun _ _ => by
      rw [dist_interp_left _ _ ht.1 ht.2,mul_pow,mul_left_comm])
  · apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_stage,mul_pow,dist_stage,Finset.mul_sum]
    apply le_of_eq
    exact Finset.sum_congr rfl (fun _ _ => by
      rw [dist_interp_right _ _ ht.1 ht.2,mul_pow,mul_left_comm])

end

namespace Pin.Show

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {x : Chip}

variable [HaveKinematics] (A : Show q s t m u)

lemma woodwind
    (tr : D.choir.Trades D.tuner S.chassis m) (hc : Cutter S.chassis x m)
    (k : Fin m.trunc) (slope : S.clock.Osc → ℝ)
    (hs : ∀ i, slope i ∈ Set.Icc 0 (capacity S.clock A.B A.g A.width x k))
    (ho : ∀ i, slope i ≠ 0 → A.Owned i) :
    ∃ (e : State D.geo (S.chassis.leafLab R x m (leaf m k))) (fee : ℝ),
      dist 0 e ≤ u * m.M ^ (-0.86 : ℝ) ∧
      ∀ a ∈ Set.Icc (nearTip m) 1, ∀ {y d exact},
        A.Test y d exact → D.ClearSong x (song s t (leaf m k) y) →
          Price exact (u/m.M) (a * fee + slope ⬝ᵥ d)
            (((voice D s t (leaf m k) y).voltage x).cash (interp 0 e a)) := by
  obtain ⟨tax,ht,pay⟩ := A.allocate hc k slope hs ho
  choose b fee short costs using fun r => A.treble tr hc (ht r)
  let v := vote S.chassis x m (leaf m k)
  have vp (r) : 0 < v r := vote_pos ..
  have wt (r) : S.chassis.wt x m (leaf m k) r ≤ m.lg ^ 100 := (hc.wt _ _).2
  have card : (Fintype.card (S.chassis.Row m (leaf m k)) : ℝ) ≤ m.lg ^ 100 := hc.card _
  have hu := A.hu
  refine ⟨stage x b,∑ r, v r * fee r,?_,?_⟩
  · apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_zero_stage]
    let M := m.lg ^ 100 / m.M ^ 2 * (u * m.lg ^ 8)^2
    apply le_trans (Finset.sum_le_card_nsmul _ _ M ?_)
    · rw [Finset.card_univ,nsmul_eq_mul]
      growth [A.hm,hu,card]
    · intro r _
      have le := wt r
      rw [Chassis.wt_eq] at le
      exact mul_le_mul ((le_div_iff₀' (by positivity)).mpr le)
        (pow_le_pow_left₀ dist_nonneg (short _) _) (sq_nonneg _) (by positivity)
  intro a ha y d exact hy h
  have ha' : a ∈ Set.Icc 0 1 := ⟨(nearTip_mem m).1.le.trans ha.1,ha.2⟩
  rw [← stage_zero, ← stage_interp _ _ _ ha', cash_stage]
  have e : a * (∑ r, v r * fee r) + slope ⬝ᵥ d =
      ∑ r, v r * (a * fee r + tax r d) := by
    rw [← pay, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_add,mul_left_comm]
  rw [e]
  refine (Price.sum fun r _ => (costs r a ha hy h).mul (vp r).le).mono ?_
  apply le_trans (Finset.sum_le_card_nsmul _ _ (m.lg^100 * dull m u) ?_)
  · rw [Finset.card_univ,nsmul_eq_mul]
    growth unfold [dull] [A.hm,hu,card]
  · intro r _
    apply mul_le_mul_of_nonneg_right _ (by unfold dull; positivity)
    change S.chassis.wt x m (leaf m k) r * m.workerAmp ≤ _
    exact (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ m.lg_gt.le))).trans (wt r)

end Pin.Show
end OAI.NumberTheory.Langlands.LatticeModifications
