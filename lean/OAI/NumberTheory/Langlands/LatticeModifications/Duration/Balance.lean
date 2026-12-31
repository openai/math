module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# Comparison assuming clearance, calibration, playback
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open EN ArithmeticIntersections Arith Filter _root_.Topology

lemma package_ratio (m : Micro) (u : TrimBits) (s v : ℝ) :
    package m u s v / u.quota m s =
      Real.exp ((u.leaves m).card * v) := by
  unfold package price target
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← u.quota_eq, mul_div_cancel_left₀ _
    (u.quota_pos ..).ne', ← Real.exp_nat_mul]

variable {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (r : Station I l y) (A : Badges)

variable {U : UFrame I}

lemma bid_ratio (v : Badge → ℝ) (i : I) :
    bid r A i v / r.quota ⊤ A i =
      ∏ b : A, Real.exp (Fintype.card (r.micro i b).Leaf * v b) := by
  simp only [bid, Station.quota, ← Finset.prod_div_distrib, package_ratio,
    Reserve.top_bits, TrimBits.top_leaves, Finset.card_univ]

lemma bid_lim (v : I → Badge → ℝ)
    (h : ∀ b : A, Tendsto (fun i => Fintype.card (r.micro i b).Leaf * v i b) U.f (𝓝 0)) :
    Tendsto (fun i => bid r A i (v i) / r.quota ⊤ A i) U.f (𝓝 1) := by
  simp_rw [bid_ratio]
  have one : ∏ _b : A, Real.exp 0 = 1 := by simp
  rw [← one]
  exact tendsto_finsetProd _ fun b _ => (Real.continuous_exp.tendsto _).comp (h b)

lemma bid_low (hr : r.Valid U A) :
    Tendsto (fun i => bid r A i (lowB r i) / r.quota ⊤ A i) U.f (𝓝 1) := by
  apply bid_lim
  intro b
  have h := (count_small r A hr b).const_mul (-8)
  rw [mul_zero] at h
  apply h.congr
  intro i
  dsimp only [lowB, low]
  ring

lemma bid_high (hr : r.Valid U A)
    {W : I → ℝ} {d : I → Badge → ℝ} (hd : Flexible r A U W d) :
    Tendsto (fun i => bid r A i (highB r W d i) / r.quota ⊤ A i) U.f (𝓝 1) := by
  apply bid_lim
  intro b
  have h := ((count_small r A hr b).const_mul 8).add (hd.ratio b)
  rw [mul_zero, add_zero] at h
  apply h.congr
  intro i
  dsimp only [highB, high]
  ring

lemma quota_pos (i) : 0 < r.quota ⊤ A i := by
  rw [Station.quota_eq]
  positivity

lemma eventual_margin (hr : r.Valid U A) :
    ∀ᶠ i in U.f, ∀ j : r.threads ⊤ A i,
      Margin (r.micro i j.1) (r.pitch ⊤ A i j) := by
  suffices g : ∀ᶠ i in U.f, ∀ b : A, ∀ l, Margin (r.micro i b)
      ((r.micro i b).fee ((r.s i).score b) l) from g.mono fun i hi j => hi j.1 _
  refine eventually_all.mpr fun b => ?_
  filter_upwards [(micro_lim _ _ hr b).eventually (margin (|r.s0.score b| + 1)),
    (hr.s.score b b.2).abs.eventually (ge_mem_nhds (lt_add_one _))] with i g h l
  apply g
  cases l
  · exact h
  · rw [Micro.fee, abs_zero]; positivity

def Clear (U : UFrame I) : Prop :=
  ∀ n, ∀ᶠ i in U.f, ∀ X, r.Allows A n i X → ∀ j, (r.route ⊤ A i X j).Clear

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] (f : Festival B T R)

lemma playback (hr : r.Valid U A) (clear : Clear r A U)
    (rec' : f.Recorded p) :
    Playback f r A U := by
  intro n k
  have big : ∀ᶠ i in U.f, ∀ b : A, ∀ l (s : S.chassis.Songs p (r.micro i b) l),
      s.Clear → ∀ t, 0 ≤ t → f.Plays k (r.x b) s t :=
    eventually_all.mpr fun b => (micro_lim r A hr b).eventually (rec' _ _ k)
  filter_upwards [clear n, big] with i cl hi X hx j
  exact hi j.1 _ _ (cl X hx j)

variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
    [(B.prime p).Central]

lemma loud (hr : r.Valid U A) (clear : Clear r A U)
    (fb : (f.fleet p).Feedback)
    (n : ℕ) :
    ∀ᶠ i in U.f, ∀ X, r.Allows A n i X → ∀ e, r.Loud (vox f e) ⊤ A i X := by
  have air : ∀ᶠ i in U.f, ∀ b : A, ∀ e : EncoreSeat (B.prime p),
      (vox f e).OnAir S.chassis (r.x b) (r.micro i b) := by
    refine eventually_all.mpr fun b => ?_
    filter_upwards [(micro_lim _ _ hr b).eventually (fb S.chassis (r.x b))] with i hi e
    exact hi (f.has_soloist _ e.actual)
  filter_upwards [clear n, air] with i cl hi X hx e j
  exact (hi j.1 e).taut (cl X hx j)

variable [BT.AptAPI.{0}] [Complete B.R] [f.lift.Sound]

theorem bridge_of (hr : r.Valid U A) (clear : Clear r A U)
    (conv : ∀ e : EncoreSeat (B.prime p), (FB.system e.C).Convolution)
    (rec' : f.Recorded p) (hd : f.Ready p) (fb : (f.fleet p).Feedback) :
    Bridge f r A U := by
  have play := playback _ _ _ hr clear rec'
  refine ⟨play, ?_, hr⟩
  intro v hv d hl a ha ε he
  obtain ⟨n,k,ha⟩ := ha
  obtain ⟨δ,hδ,h₁,h₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ k * (2*δ) ≤ ε := by
    let M := max k 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have g : 0 < min (ε/(M*2)) 1 := by positivity
    refine ⟨_,g,min_le_right _ _, ?_⟩
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left k 1) (by norm_num)) g.le) ?_
    exact (le_div_iff₀' (mul_pos hM (by norm_num))).mp (min_le_left _ _)
  have below : 1 - δ < 1 := by linarith
  have above : 1 < 1 + δ := by linarith
  filter_upwards [ha, eventual_margin _ _ hr, play n 64, loud _ _ _ hr clear fb n,
    (bid_low _ _ hr).eventually (le_mem_nhds below),
    (bid_high _ _ hr hl).eventually (ge_mem_nhds above),
    (hr.lot ⊤).eventually (le_mem_nhds below), hl.ample]
    with i ha margin play loud lo hi lot ht b w hw hw' hb e
  have qm : 0 < r.quota ⊤ A i := quota_pos ..
  let c := 2 * δ * r.quota ⊤ A i
  have hn : 0 ≤ c := mul_nonneg (by positivity) qm.le
  have low : 0 ≤ (1-δ) * r.quota ⊤ A i := mul_nonneg (sub_nonneg.mpr h₁) qm.le
  refine le_trans (bill f e r A d v b a i (hv i) w c hw.le hw' hn hb ?_) ?_
  · intro x hx
    have hx' : r.Allows A n i x := ha.1 x hx
    have hp := pays_rectangle f e r A (conv e) hd d i x (v.W_pos _) (W := v.W) le_rfl ht
      (loud _ hx' e) (fun j => ⟨play x hx' j _ ((v.W_pos _).trans_le
        (ht j.1 j.1.2)).le, margin j⟩)
    refine ⟨_, ?_, hp.mono low ((le_div_iff₀ qm).mp lo) ?_⟩
    · rw [Station.rk_cut _ _ _ _ (hd.member _ e.actual).toValid.rankLaw _ (loud _ hx' e)]
      exact (le_div_iff₀ qm).mp lot
    · refine ((div_le_iff₀ qm).mp hi).trans_eq ?_
      unfold c; ring
  · have budget : (a i).card * r.quota ⊤ A i ≤ k * unit f r A i := by
      rw [Station.quota_eq, Reserve.top_mass]
      exact ha.2
    rw [show (a i).card * c / unit f r A i =
        ((a i).card * r.quota ⊤ A i / unit f r A i) * (2*δ) by unfold c; ring]
    have ratio := (div_le_iff₀ (show 0 < unit f r A i from Station.unit_pos ..)).mpr budget
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ratio (by positivity)).trans h₂) hw.le

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
