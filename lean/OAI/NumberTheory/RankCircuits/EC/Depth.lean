module
public import OAI.NumberTheory.RankCircuits.EC.Postage

/-!
# Collision water

The depth divisor of a full nonzero point, and the clear part
(only places over clean primes). This uses principal divisors
of the theta values: thus the divisor is locally realized, including
exact finite-place rounding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real

variable {E : Env} (J : Job E) {P : Pt}

def depth (P : Pt) : Divisor J.K :=
  J.postage (E.height P) - Divisor.prin (J.read (E.T.sigma P.up))

lemma depth_deg (P) : (J.depth P).deg = E.height P + (J.postage 0).deg := by
  simp [depth,postage]

lemma depth_exp (hp : P ∈ J.full) (ne : P ≠ 0) (v : Place J.K) :
    E.delta (J.world v) P * exp (J.depth P v) = exp (J.postage 0 v) := by
  have pos : 0 < E.delta (J.world v) P := by mist only [ne]
  rw [depth,Divisor.sub_apply,Divisor.prin_apply,←J.world_v,J.incl_read (J.sigma_mem (by simpa)),
    E.metric,pr_up,E.logN_level _ hp,J.loss_arch,
    exp_sub,exp_log (by positivity),postage,postage,map_zero,zero_add,Divisor.add_apply,exp_add]
  mist only [pos]

lemma depth_lower (hp : P ∈ J.full) (ne : P ≠ 0) (v : Place J.K) :
    exp (-J.depth P v) ≤ E.rho (J.world v) P := by
  mist only [J.depth_exp hp ne v,J.postage_coin 0 v]

lemma depth_nonneg (hp : P ∈ J.full) (ne : P ≠ 0) : 0 ≤ J.depth P := by
  intro v
  rw [Divisor.zero_apply]
  mist only [J.depth_lower hp ne v]

def pool (P : Pt) : Divisor J.K where
  val v := if J.postage 0 v = 0 then J.depth P v else 0
  cofinite := by
    filter_upwards [(J.depth P).cofinite] with v hv; simp [hv]
  consistent := fun h ↦ by rw [(J.postage 0).consistent h, (J.depth P).consistent h]
  realized := fun v ↦ by
    split
    · exact (J.depth P).realized v
    · exact ⟨1,by simp⟩

lemma pool_nonneg (hp : P ∈ J.full) (ne : P ≠ 0) : 0 ≤ J.pool P := by
  intro v
  dsimp [pool]
  exact ite_nonneg (J.depth_nonneg hp ne v) le_rfl

lemma pool_le (hp : P ∈ J.full) (ne : P ≠ 0) : J.pool P ≤ J.depth P := by
  intro v
  dsimp [pool]
  split
  · exact le_rfl
  · exact J.depth_nonneg hp ne v

lemma pool_height (hp : P ∈ J.full) (ne : P ≠ 0) :
    (J.pool P).deg ≤ E.height P + (J.k:ℝ)^7 := by
  refine (Divisor.deg_mono (J.pool_le hp ne)).trans ?_
  rw [depth_deg]
  exact add_le_add le_rfl (by simpa using J.postage_deg 0)

def Fair (v : Place J.K) :=
  ∃ p ∉ E.bad, ∃ e, v = .fin ⟨p,e⟩

lemma fair_iff (v) : J.Fair v ↔ J.postage 0 v = 0 := by
  constructor
  · rintro ⟨p,hp,e,rfl⟩
    rw [postage_fin,ite_eq_right hp]
  have hk : (0:ℝ) < J.k := by exact_mod_cast J.k_pos
  rcases v with e|⟨p,e⟩
  · rw [postage_arch,zero_add]
    exact fun h ↦ False.elim ((pow_pos (by positivity) _).ne' h)
  intro h
  refine ⟨p,fun hp ↦ ?_,e,rfl⟩
  rw [postage_fin,ite_eq_left hp] at h
  have := Real.log_pos (by exact_mod_cast p.prop.one_lt : (1:ℝ) < p.val)
  exact (mul_pos (by positivity) (by positivity)).ne' h

lemma fair_of_pool {v} (h : 0 < J.pool P v) : J.Fair v := by
  rw [fair_iff]
  exact by_contra fun e ↦ by simp [pool,e] at h

lemma Fair.coin {J : Job E} {v} (f : J.Fair v) : J.coin (J.world v) = 1 := by
  mist only [(J.fair_iff v).mp f,J.postage_coin 0 v]

lemma pool_exp (hp : P ∈ J.full) (ne : P ≠ 0) {v} (f : J.Fair v) :
    E.rho (J.world v) P = exp (-J.pool P v) := by
  have h := (J.fair_iff v).mp f
  simp only [pool,h,ite_true]
  mist only [h,J.depth_exp hp ne v,f.coin]

lemma pool_small (hp : P ∈ J.full) (ne : P ≠ 0) {v} (h : 0 < J.pool P v) :
    E.rho (J.world v) P < 1 := by
  rw [J.pool_exp hp ne (J.fair_of_pool h),exp_lt_one_iff,neg_lt_zero]
  exact h

def Tempered (A : ℝ) (P : Pt) : Prop :=
  ∃ d : Divisor J.K, 0 ≤ d ∧ d.deg ≤ A ∧
    ∀ v, ¬J.Fair v →
      exp (-d v) ≤ E.rho (J.world v) P * J.coin (J.world v)

variable {J} {A : ℝ}

lemma Tempered.ne (h : J.Tempered A P) : P ≠ 0 := by
  obtain ⟨_,_,_,e⟩ := h
  specialize e (.arch J.incl) (by rintro ⟨_,_,_,eq⟩; cases eq)
  mist only [e]

lemma pool_lower {n : ℕ} (hn : n ≤ J.fullN) (h : J.Tempered A (n • P))
    (hp : P ∈ J.full) :
    P ≠ 0 ∧ E.height P ≤ (J.pool P).deg + (A + (J.k:ℝ)^7) := by
  have ne : P ≠ 0 := by rintro rfl; simpa using h.ne
  obtain ⟨d,hd,deg,r⟩ := h

  have cmp : J.depth P ≤ J.pool P + d + J.postage 0 + J.postage 0 := by
    intro v
    simp only [pool,Divisor.add_apply]
    split
    · rename_i hv
      rw [hv,add_zero,add_zero]
      exact le_add_of_nonneg_right (hd v)
    · rename_i hv
      rw [← J.fair_iff] at hv
      rw [zero_add,←exp_le_exp,exp_add,exp_add]
      mist only [J.depth_exp hp ne v,J.postage_coin 0 v, r v hv,
        hn,J.loss_full (J.world v)]
  have := Divisor.deg_mono cmp
  simp only [depth_deg,Divisor.deg_add] at this
  exact ⟨ne,by linarith only [this,deg,J.postage_deg 0]⟩

end OAI.NumberTheory.RankCircuits.EC.Job
