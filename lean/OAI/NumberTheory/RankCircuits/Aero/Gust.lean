module

public import OAI.NumberTheory.RankCircuits.Aero.Beam
public import OAI.NumberTheory.RankCircuits.Aero.Peak
public import OAI.NumberTheory.RankCircuits.Aero.Plain

/-! # Upper bounded plays -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Entry log growth witness. -/
structure Gust (v : AbsoluteValue L ℝ) (x : α → L) (g : ℝ) : Prop where
  nn : 0 ≤ g
  le (a) : 2 * max 1 (v (x a)) ≤ Real.exp g

variable {v : AbsoluteValue L ℝ} {x : α → L} {g : ℝ}

lemma Gust.cell_le (h : Gust v x g) (a : α) (j k) :
    v (cell (x a) j k) ≤ Real.exp (g*j) := by
  rw [cell,map_mul,map_pow,mul_comm g,Real.exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h.le a) _)
  rw [mul_pow]
  apply mul_le_mul _ _ (pow_nonneg (v.nonneg _) _) (by positivity)

  · refine le_trans (b := (j.choose k : ℝ)) ?_ (by exact_mod_cast Nat.choose_le_two_pow j k)
    exact v.apply_nat_le_self _
  · exact (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (Nat.sub_le ..))


lemma Gust.brick_le (h : Gust v x g) (a : Fin n → α) {j} {d : ℝ}
    (hj : weight j ≤ d) (k) :
    v (brick (x ∘ a) j k) ≤ Real.exp (g*d) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj h.nn))
  rw [brick,map_prod,weight,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h.cell_le ..)


lemma gust_exists {I : Type} [Finite I] [Finite α] (v : AbsoluteValue L ℝ) (x : I → α → L) :
    ∃ g, 0 ≤ g ∧ ∀ i, Gust v (x i) g := by
  let f (p : I × α) := 2 * max 1 (v (x p.1 p.2))
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 c,le_max_left ..,fun i => ⟨le_max_left .., fun a => ?_⟩⟩
  exact (hc (Set.mem_range_self (i,a))).trans ((le_max_right ..).trans (Real.add_one_le_exp _ |>.trans' (by linarith)))




variable [Finite α] [Nonempty α]

lemma wave_via (P : Market S.Site L) (hk : 0 ≤ P.k) (hg : Gust P.v x g)
    (p q : S.Site) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    wave (n:=n) P p q r s x ≤ stamp P p id +
      coin (P.k*(g*r) +
        P.q.dist p p * (mass (Set.range (@id (Fin n → α))) +
          (mass (Batch n r) + mass (Batch n s))) +
        P.q.dist p q * mass (Batch n s)) := by
  let A (a : Fin n → α) (i : Batch n r) (j : Batch n s) := brick (x ∘ a) i j
  have h := (fare_one P p q).send p A
  simp only [mul_one] at h
  rw [map_add, ←add_assoc]
  exact h.trans (add_le_add (beam_via hk p A id (fun _ _ => congrArg A)
    (fun a i _ => hg.brick_le a (batch_le i hr) _)) le_rfl)

variable {na : Bool} {k} (p : PF.Rep S v na k)




lemma step_zero (q : S.Site) : ∃ d, Scene.Step 0 q d := by
  obtain ⟨a,x,rfl⟩ := Scene.exists_site q
  exact ⟨dist 0 x,by simpa using Scene.Step.apt a 0 x⟩

lemma stamp_bounded (q : S.Site) (f : α → β) :
    ∃ C, ∀ᶠ i in p.f, stamp (plain i.price) q f ≤ stamp (plain i.price) 0 id + coin C := by
  obtain ⟨d,h⟩ := step_zero q
  obtain ⟨C,hC⟩ := ((p.good.step h).mul_const (rangeLog f)).isBoundedUnder_le
  exact ⟨C,(eventually_map.mp hC).mono fun i hi => (stamp_move 0 q f).trans
    (add_le_add (stamp_mono _ fun _ _ => congrArg f) (coin_mono hi))⟩

lemma core_mass_bound (x y : ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    ∃ C, ∀ᶠ i in p.f,
      i.price.dist (S.core x) (S.core y) * mass (Batch n (d*i.t)) ≤
      dist x y * n * Real.log i.t + C := by
  obtain ⟨C,hC⟩ := (((p.good.core_fast x y).mul_const (n:ℝ)).add
    ((p.good.step (.core x y)).mul_const (n*Real.log (d+1)))).isBoundedUnder_le
  refine ⟨C, ?_⟩
  filter_upwards [eventually_map.mp hC] with i hi
  refine (mul_le_mul_of_nonneg_left (mass_batch hd (by exact_mod_cast i.pos)) (i.price.dist_nonneg ..)).trans ?_
  linarith


lemma wave_core_bound (hk : 0 ≤ k) (x : α → L) (a b : ℝ)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    ∃ C, ∀ᶠ i in p.f,
      wave (n:=n) (plain i.price) (S.core a) (S.core b) (r*i.t) (s*i.t) x ≤
        stamp (plain i.price) 0 id + coin (dist a b * n * Real.log i.t + C) := by
  obtain ⟨g,_,hg⟩ := gust_exists v (fun _ : Unit => x)
  obtain ⟨A,hA⟩ := core_mass_bound p a a hr n
  obtain ⟨B,hB⟩ := core_mass_bound p a a hs n
  obtain ⟨C,hC⟩ := core_mass_bound p a b hs n
  obtain ⟨D,hD⟩ := stamp_bounded p (S.core a) (@id (Fin n → α))
  obtain ⟨E,hE⟩ := ((p.good.step (.core a a)).mul_const
    (mass (Set.range (@id (Fin n → α))))).isBoundedUnder_le
  refine ⟨k*g*r + A+B+C+D+E, ?_⟩
  filter_upwards [hA,hB,hC,hD,eventually_map.mp hE] with i ia ib ic ih ie
  have t0 : (0:ℝ) < i.t := by exact_mod_cast i.pos
  refine (wave_via _ (div_nonneg hk t0.le) (hg ()) _ _ (mul_nonneg hr t0.le) _).trans
    ((add_le_add ih le_rfl).trans ?_)
  rw [add_assoc,← map_add]

  refine add_le_add le_rfl (coin_mono ?_)
  rw [dist_self] at ia ib
  dsimp [plain]
  rw [show k / (i.t:ℝ) * (g * (r*i.t)) = k*g*r by field_simp]
  linear_combination ia + ib + ic + ie

variable (σ : K →+* L) (M : Mesh)

lemma packet_bound (hk : 0 ≤ k) {z : Sensor K α} (hz : 0 ≤ z.size) (o : Pick n) :
    ∃ C, ∀ᶠ i in p.f, packet (plain i.price) σ M i.t z o ≤
      stamp (plain i.price) 0 id + coin C := by
  cases o
  · exact ⟨0,.of_forall fun i => by rw [packet_none,map_zero,add_zero]; exact (stock_stamp ..).pos⟩
  rename_i o
  obtain ⟨C,hC⟩ := wave_core_bound p hk (fun a => σ (z.read a)) z.plus z.minus
    (cutP_nn (M.step_pos z).le (some o)) (cutM_nn (M.step_pos z).le (some o)) n
  refine ⟨C - debit M 1 z (some o), hC.mono fun i hi => (add_le_add hi le_rfl).trans ?_⟩
  rw [add_assoc,←map_add]
  refine add_le_add le_rfl (coin_mono ?_)
  simp only [space hz,debit_eq,units,Option.elim,ideal,Real.log_one]
  exact le_of_eq (by ring)


lemma boxes_bound (hk : 0 ≤ k) (n : ℕ) {x : Config S K α} (hx : x.Good) :
    ∃ C : ℝ, ∀ᶠ (i : PF.State S v na k) in p.f, ∀ u ∈ boxes (plain i.price) σ M n i.t x, cost u ≤ C := by
  suffices ∃ C : ℝ, ∀ᶠ (i : PF.State S v na k) in p.f, ∀ u ∈ boxes (plain i.price) σ M n i.t x,
      u ≤ stamp (plain i.price) 0 id + coin C by
    obtain ⟨C,hC⟩ := this
    obtain ⟨D,hD⟩ := ((p.good.step (.refl 0)).mul_const (mass (Fin n → α))).isBoundedUnder_le
    refine ⟨D+C,?_⟩
    filter_upwards [hC,eventually_map.mp hD] with i hi hd u hu
    refine (cost_mono (hi u hu)).trans ?_
    rw [cost_coin,cost_stamp,EReal.coe_add]
    rw [QPrice.dist_eq, Finset.pair_eq_singleton] at hd
    exact add_le_add (EReal.coe_le_coe hd) le_rfl
  induction x using Config.induction_on
  case zero =>
    exact ⟨0,.of_forall fun i => by simp; exact (stock_stamp ..).pos⟩
  case add h g =>
    obtain ⟨C,hC⟩ := h (good_add.mp hx).1
    obtain ⟨D,hD⟩ := g (good_add.mp hx).2
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with i hic hid
    rw [map_add]
    rintro _ ⟨_,hu,_,hv,rfl⟩
    exact (add_le_add (hic _ hu) (hid _ hv)).trans (by
      rw [add_add_add_comm,(stock_stamp ..).hand.eq,map_add])

  case record q B f =>
    simpa [repeatBy_stamp] using stamp_bounded p q (fun a : Fin n → α => fun i => f (a i))
  case mask =>
    choose C hC using packet_bound (n:=n) p σ M hk (good_sensor.mp hx)
    obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
    refine ⟨D,(eventually_all.mpr hC).mono fun i hi => ?_⟩
    rw [boxes_sensor]
    rintro _ ⟨o,rfl⟩
    exact (hi o).trans (add_le_add le_rfl (coin_mono (hD (Set.mem_range_self _))))
