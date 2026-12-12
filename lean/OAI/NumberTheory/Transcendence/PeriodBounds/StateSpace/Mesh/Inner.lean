module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.BlockAction
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ReynoldsEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoarsePartition
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Telescope

/-!
# Fine blocks: entropy estimates after rotation

For the second part of the pool estimate. Perturb output in very
low digits. On the input side how much entropy is needed to send
the change in an activation statistic?

* Root-mean-square change bound on input, off tiny exceptional set.
  Like in Yaw but now with the **inverse** implementation model.
* `crossings` gives entropy cost to send change of coarse labels
  and also probability bounds for which copies are affected
  at all down through position -R.
* Resend statistic on affected copies.

Also assembling overall `PoolClaim` and proving `CombClaim` here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
namespace Pool
open Filter Arena ThermalShift Cube Bond OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.MixedTate.Interpolation Matrix

variable [Digit] {I Ω : Type} [Fintype I] {μ : Law Ω}
/-! ## RMS change -/

lemma rss_move (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) :
    ∃ b : Bond, ∀ k : ℤ, k ≤ 0 → ∀ᶠ n in atTop,
      ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p k μ x x' →
          μ.prob (fun ω => √(Nat.card I) * 2 * tick k <
            rss (x ω).xy (x' ω).xy) ≤ b.fee n := by
  obtain ⟨L,left⟩ := Cube.reverse I K
  obtain ⟨a,price⟩ := piece_test I L
  obtain ⟨b,hb⟩ := (a.decay_fee.const_mul 2).major.exists
  refine ⟨b, fun k hk => ?_⟩
  filter_upwards [((decay_tick.const_mul L).const_mul 2).clear (tick_pos k)] with n hn
  intro g p s f ort tr Ω μ x x' h
  obtain ⟨-,gg,-,t,e,_,_,_,_,mk⟩ := left (orth_det ort) tr.toModel
  have go : star g⁻¹ * g⁻¹ = 1 := by
    nth_rw 1 [Matrix.inv_eq_left_inv ort]
    rwa [star_star]
  have pieces := (price go (mk tr)).2
  refine (μ.prob_mono ?_).trans ((pieces.cost_pair h).trans (hb n))
  rintro ω _ high ⟨hx,hy⟩
  obtain ⟨⟨near,small⟩,z⟩ := pieces.fine _ _ k hk (h.same ω)
  have q := z hx.1 hy.1 (hx.2 _ (near.trans small))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at q
  apply high.not_ge
  refine q.trans ?_
  linear_combination √(Nat.card I) * hn

variable {n R i : ℕ}

structure RareChange (R i : ℕ) (b : ℝ) (μ : Law Ω) (x x' : Ω → box I n) : Prop where
  fits : R ≤ n
  change :
    μ.prob (fun ω => √(Nat.card I) * 2 * tick (cutoff R i) <
      rss (x ω).xy (x' ω).xy) ≤ b
  crossing :
    ∑ j, μ.prob (fun ω =>
      through (-(R:ℤ)) (x ω) j ≠ through (-(R:ℤ)) (x' ω) j)
      ≤ risk 2 * Nat.card I * root (R+i)
  correction :
    μ.H (fun ω => blocks 0 (x' ω).xy - blocks 0 (x ω).xy) ≤
      Nat.card I * news 2 (root (R+i))

omit [Fintype I] in
private lemma scale_fine {k : ℤ} (hk : -(R:ℤ) ≤ k) :
    √(Nat.card I) * 2 * tick (cutoff R i) ≤
      √(Nat.card I) * (2 * (root (R+i))^2 * tick k) := by
  rw [mul_assoc, root_sq, mul_assoc (2:ℝ), ← tick_add]
  gcongr
  exact tick_strict.monotone (by unfold cutoff; omega)

theorem rareChange (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) :
    ∃ b : Bond, ∀ R i : ℕ, ∀ᶠ n in atTop,
      ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p (cutoff R i) μ x x' →
          RareChange R i (b.fee n) μ x x' := by
  obtain ⟨b,h⟩ := rss_move I K
  refine ⟨b, fun R i => ?_⟩
  filter_upwards [h (cutoff R i) (by unfold cutoff; omega),
    rooms (-(R:ℤ)) (R+i), rooms 0 (R+i), vanish I (R+i) b.decay_fee]
    with n hc rr rz hv g p s f ort tr Ω μ x x' hp
  have h0 := hc ort tr hp
  obtain ⟨a,b⟩ := hv _ h0
  let pick := fun k (hk : -(R:ℤ) ≤ k) (rm : Rooms n k (root (R+i))) =>
    crossings x' (fun ω => (x ω).xy) hp.uniform' (fun ω => (x' ω, x ω))
      (by simp; intros; constructor <;> simp_all only) rm
      (c := 2) (by norm_num) _ a b (fun ω sm => by
        rw [rss_symm]
        exact (not_lt.mp sm).trans (scale_fine hk))
  refine ⟨by have := rr.lo; omega, h0, ?_, (pick 0 (by omega) rz).2⟩
  have q := (pick _ le_rfl rr).1
  simpa only [ne_eq, eq_through rr.lo rr.hi, eq_comm] using q

lemma cut_test : Comb.CutTest where
  tick_pos := tick_pos
  coarse := cut_coarse
  fine I _ _ K R i := by
    obtain ⟨b,h⟩ := rareChange I K
    filter_upwards [h R i, rooms (-(R:ℤ)) (R+i),
      b.decay_fee.clear (pow_pos (root_pos (R+i)) 2)] with n hn r fee g p s f ort tr Ω μ x x' hp
    refine r.cut x _ hp.uniform _ ((hn ort tr hp).change.trans fee)
      fun _ sm => (not_lt.mp sm).trans (scale_fine le_rfl)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {x x' : Ω → box (κ × ι) n} {b : ℝ}

lemma affected_risk (s : RareChange R i b μ x x') :
    ∑ j, μ.prob (fun ω => affected R (x ω) (x' ω) j) ≤
      risk 2 * Nat.card (κ × ι) * root (R+i) := by
  refine le_trans ?_ s.crossing
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum (fun j _ => μ.union_bound _ _ ?_)
  rintro _ _ ⟨k,h⟩
  exact ⟨k, Finset.mem_univ _, h⟩

def budget (ι : Type) (L : ℝ) (k : ℕ) :=
  Nat.card ι * news 2 (root k) +
    mist (risk 2 * Nat.card ι * root k) (L * (k + 1))

lemma budget_decay (ι : Type) (L : ℝ) : Decays (budget ι L) := by
  apply ((news_decay 2).const_mul _).add
  have e := (root_decay.const_mul (risk 2 * Nat.card ι)).sqrt
  exact ((e.mul_const 2).add ((e.linear_mul.add e).const_mul L)).congr fun k => by
    unfold mist
    ring

omit [Digit] in
private lemma many {p : κ → ℝ} (hp : ∀ j, 0 ≤ p j)
    {t L : ℝ} (hl : 0 ≤ L)
    (h : ∑ j, p j ≤ Nat.card κ * t) :
    ∑ j, mist (p j) L ≤ Nat.card κ * mist t L := by
  unfold mist
  rw [← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ √(Nat.card κ) * √(∑ j, p j) := by
      simpa [Nat.card_eq_fintype_card] using Real.sum_sqrt_mul_sqrt_le Finset.univ
        (fun _ => (zero_le_one : (0:ℝ) ≤ 1)) hp
    _ ≤ √(Nat.card κ) * √(Nat.card κ * t) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by positivity), ← mul_assoc, Real.mul_self_sqrt (by positivity)]

lemma expense (s : RareChange R i b μ x x')
    (Y : Type) [Finite Y] {L : ℝ} (hl : 0 ≤ L)
    (small : width Y ≤ L * ((R+i:ℕ) + 1))
    (msg : Ω → κ → Y) :
    μ.H (fun ω =>
      (blocks 0 (x' ω).xy - blocks 0 (x ω).xy, resend R (x ω) (x' ω) (msg ω))) ≤
      Nat.card κ * budget ι L (R+i) := by
  classical
  refine (μ.H_pair_le _ (fun ω => resend R (x ω) (x' ω) (msg ω))).trans ?_
  rw [budget, mul_add]
  apply add_le_add
  · simpa only [Nat.card_prod, Nat.cast_mul, mul_assoc] using s.correction
  · let p j ω := affected R (x ω) (x' ω) j
    refine (μ.H_pi_le _).trans (le_trans ?_ (many (fun j => μ.prob_nonneg (p j))
      (by positivity) ?_))
    · exact Finset.sum_le_sum fun j _ => (H_option μ (p j) (fun ω => msg ω j)).trans
        (mist_mono (width_nonneg Y) le_rfl small)
    · refine (affected_risk s).trans_eq ?_
      rw [Nat.card_prod, Nat.cast_mul]; ring

section
variable {Y : κ → Type}
  (h : (Region.dark R).all ι ≤ radial n)
  (F : (j : κ) → innerLabels ι R → Y j)

omit [Fintype ι] [Fintype κ] in
theorem read_head {u v : box (κ × ι) n}
    (e : readings h F u = readings h F v) :
    through 0 u = through 0 v := by
  funext ⟨j,k⟩
  have q := congrFun e j
  erw [readings, readings, focusHead_eq, focusHead_eq, Prod.mk.injEq] at q
  exact congrFun q.2 k

def fuel (ι : Type) : ℝ := Nat.card ι * Real.log Digit.val

lemma read_expense (s : RareChange R i b μ x x')
    {L : ℝ} (hl : 0 ≤ L) (rate : fuel ι ≤ L) :
    μ.H (fun ω => (readings h F (x ω), readings h F (x' ω))) -
      μ.H (fun ω => readings h F (x ω)) ≤ Nat.card κ * budget ι L (R+i) := by
  classical
  let msg ω j := focus h ((radial n).rows (x' ω) j)
  have pay := expense s (innerLabels ι R) hl (by
    -- Cf. PeriodBounds.StateSpace.Step.Heat
    simp [innerLabels, width_all, Region.len]
    calc
      _ = fuel ι * R := by rw [fuel, Nat.card_eq_fintype_card]; ring
      _ ≤ L * R := by gcongr
      _ ≤ _ := by gcongr; linarith [show (0:ℝ) ≤ i by positivity]) msg
  refine le_trans ?_ pay
  rw [sub_le_iff_le_add']
  refine (μ.H_mono ?_).trans (μ.H_pair_le _ _)
  intro ω _ τ _ e
  simp only [Law.pair_apply, Prod.mk.injEq] at e ⊢

  obtain ⟨old,d,e⟩ := e
  refine ⟨old, funext fun j => ?_⟩
  have same (w : Ω) (u : ¬ affected R (x w) (x' w) j) :
      readings h F (x w) j = readings h F (x' w) j :=
    focusHead_head _ (funext fun k => of_not_not fun h => u ⟨k,h⟩) _
  have opt := congrFun e j
  rw [resend, resend] at opt
  split_ifs at opt
  · erw [readings, readings, focusHead_eq, focusHead_eq]
    refine Prod.ext (congrArg (F j) (Option.some.inj opt)) ?_
    funext k
    apply (eq_through (k := 0) (by omega) (by omega) (x' ω) (x' τ) (j,k)).mp
    have init : blocks 0 (x ω).xy = blocks 0 (x τ).xy :=
      funext fun k => (eq_through (by omega) (by omega) _ _ k).mpr
        (congrFun (read_head h F old) k)
    rw [init, sub_left_inj] at d
    rw [d]
  · rename_i v w
    rw [← same _ v, ← same _ w, old]

end

omit [Digit] in
private lemma fee_rows (a : Bond) :
    ∃ rows : ℕ → Bond, (∀ R i, (rows R).fee i = a.fee (R+i)) ∧
      Summable fun t : ℕ × ℕ => a.fee (t.1 + t.2) := by
  let s (R : ℕ) := Real.exp (-a.rate) ^ R
  have nn (R) : 0 ≤ s R := by unfold s; positivity
  have h : Summable s := summable_geometric_of_lt_one (by positivity) a.ratio_lt
  refine ⟨fun R => {a with amp := a.amp * s R, amp_nn := mul_nonneg a.amp_nn (nn R)}, ?_, ?_⟩
  · intro R i
    rw [fee_add_nat,fee,fee]
    exact mul_right_comm ..
  · exact (h.mul_of_nonneg (summable_fee a) nn a.fee_nonneg).congr fun t =>
      (mul_comm ..).trans (a.fee_add_nat _ _).symm

theorem deep_test : Comb.DeepTest := by
  intro ι _ _ L
  let r := max 0 (max (fuel ι) L)
  have hr : 0 ≤ r := le_max_left ..
  obtain ⟨a,ha⟩ := (budget_decay ι r).major.exists
  obtain ⟨rows,eq,sum⟩ := fee_rows a
  refine ⟨a, risk 2, rows, by unfold risk; norm_num, eq, sum, ?_⟩
  intro κ _ _ K
  obtain ⟨b,hb⟩ := rareChange (κ × ι) K
  refine ⟨b, fun R i ε he => ?_⟩
  filter_upwards [hb R i, eventually_ge_atTop R] with n hn hrn
  refine ⟨?_, ?_⟩
  · exact CuspComparison.Straddles.radial' hrn
  intro g p s f ort tr Ω μ x x' hp
  have q := hn ort tr hp
  have price : Nat.card κ * budget ι r (R+i) ≤ Nat.card κ * (rows R).fee i + ε :=
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      ((ha _).trans_eq (eq R i).symm) (by positivity)) he
  have e : √(tick (-(R:ℤ) - i)) = root (R+i) := by
    rw [root, show -(R:ℤ)-i = -((R+i:ℕ):ℤ) by omega]
  refine ⟨q.change, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact le_add_of_le_of_nonneg q.crossing he
  · rw [e]; exact le_add_of_le_of_nonneg (affected_risk q) he
  · intro Y _ size msg
    refine (expense q Y hr ?_ msg).trans price
    refine size.trans ?_
    gcongr
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact Nat.le_add_right ..
  · intro Y h F
    exact (read_expense h F q hr ((le_max_left ..).trans (le_max_right ..))).trans price

/-- Also allowing zero limit tolerance by modest choices of C and
Bond for the main terms; we can assume the vanishing terms are
*smaller* than these rates since i and R are fixed. -/
theorem fine (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) :
    ∃ (a : Bond) (C : ℝ), 0 < C ∧
     ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K : ℝ),
      ∃ b : Bond, ∀ (R i : ℕ) (ε : ℝ), 0 ≤ ε → ∀ᶠ n in atTop,
       (Region.dark R).all ι ≤ radial n ∧
       ∀ {g : Matrix (κ × ι) (κ × ι) ℝ} {p : Equiv.Perm (box (κ × ι) n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p (cutoff R i) μ x x' →
          FineTest a C ε L (b.fee n) R i μ x x' := by
  obtain ⟨a,C,rows,h,eq,_,deep⟩ := deep_test ι L
  refine ⟨a,C,h, fun κ _ _ K => (deep κ K).imp fun b u R i ε e => ?_⟩
  filter_upwards [u R i ε e] with n hn
  refine ⟨hn.1, ?_⟩
  intro g p s f ort tr Ω μ x x' hp
  have q := hn.2 ort tr hp
  have price : Nat.card κ * (rows R).fee i + ε ≤ Nat.card κ * a.fee i + ε := by
    rw [eq]
    gcongr
    exact a.fee_anti (by omega)
  exact ⟨q.change, q.crossing, q.affected_copies,
    fun Y _ sz msg => (q.correction Y sz msg).trans price,
    fun Y h F => (q.conditional Y h F).trans price⟩

lemma estimates [CodeLaw] : Estimates where
  coarse := coarse
  fine ι _ _ L := by
    obtain ⟨a,C,h,g⟩ := fine ι L
    exact ⟨a,C,h, fun κ _ _ K => (g κ K).imp fun _ f R i ε he => f R i ε he.le⟩
  swap := paired_swap
  through_blocks := through_blocks
  pool I _ _ K := (pooled I K).imp fun _ h {_ _ _} ort => h (orth_det ort)
  summable := summable_fee

end Pool

theorem PoolClaim.of_prerequisites [CodeFacts] : PoolClaim :=
  Pool.estimates

theorem combTheorem : CombClaim :=
  ⟨Pool.piece_test, Pool.cut_test, Pool.deep_test⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
