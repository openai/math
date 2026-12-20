module

public import OAI.NumberTheory.ShaFiniteness.FS.Plate
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Continuity

/-!
# Calibration and local power laws
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.RankCircuits.Square.Stamp

variable (s : Stamp) (q : Nat.Primes)

theorem lo_pos {d} (hd : 0 ≤ d) : s.lo q d = d/s.b - s.err q :=
  congrArg (· - s.err q) (min_eq_right (div_le_div_of_nonneg_left hd s.pos s.lt.le))

theorem lo_neg {d} (hd : 0 ≤ d) : s.lo q (-d) = -(d/s.a) - s.err q := by
  rw [lo, neg_div, neg_div, min_eq_left]
  exact neg_le_neg (div_le_div_of_nonneg_left hd s.pos s.lt.le)

theorem err_nonneg : 0 ≤ s.err q :=
  div_nonneg (mul_nonneg s.t_pos.le (Real.log_nonneg (by exact_mod_cast q.prop.one_le))) s.pos.le

theorem lo_mono : Monotone (s.lo q) :=
  fun _ _ h => sub_le_sub_right
    (min_le_min (div_le_div_of_nonneg_right h s.pos.le) (div_le_div_of_nonneg_right h s.pos'.le)) _

end OAI.NumberTheory.RankCircuits.Square.Stamp

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Board

variable (P : Board D W s) {X Y : P.obj.Cut} (u : FinPlace D.K)

@[simp] theorem red_bot : P.red u ⊥ = ⊥ := (P.can 0).red_bot _
@[simp] theorem red_top : P.red u ⊤ = ⊤ := (P.can 0).red_top _
@[simp] theorem rank_red (X) : (P.red u X).rank = len X := (P.can 0).rank_red ..


variable {T U : D.Bop}

theorem hot_add (h : T.Rat) (k : U.Rat) : P.hot u (T+U) = P.hot u T + P.hot u U := by
  apply (P.sync (h.add k) 0 0 u).unique
  rw [P.act_add h k]
  exact (P.sync h 0 0 u).add (P.sync k 0 0 u)

attribute [simp] hot_one

@[simp] theorem hot_zero : P.hot u 0 = 0 := by
  simpa using (P.hot_add u D.rat_zero D.rat_zero).symm

theorem hot_neg (h : T.Rat) : P.hot u (-T) = -P.hot u T := by
  rw [eq_neg_iff_add_eq_zero, ← P.hot_add u h.neg h, neg_add_cancel, P.hot_zero]

theorem hot_sub (h : T.Rat) (k : U.Rat) :
    P.hot u (T-U) = P.hot u T - P.hot u U := by
  rw [sub_eq_add_neg, P.hot_add u h k.neg, P.hot_neg u k, sub_eq_add_neg]

theorem hot_sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop} (h : ∀ i ∈ s, (f i).Rat) :
    P.hot u (∑ i ∈ s, f i) = ∑ i ∈ s, P.hot u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    simp only [Finset.forall_mem_insert] at h
    rw [P.hot_add u h.1 (.sum _ h.2), ih h.2]

theorem hot_commute (h : T.Rat) (k : U.Rat) (e : Commute T U) :
    Commute (P.hot u T) (P.hot u U) := by

  unfold Commute SemiconjBy
  rw [← P.hot_mul h k, ← P.hot_mul k h, e.eq]

theorem hot_commute_power (h : T.Rat) (d) :
    Commute (P.hot u T) (P.power u d) :=
  P.hot_commute u h (D.rat_lift (D.rat_pow ..))
    ((D.scalar_lift (D.scalar_pow ..)).commute _).symm

theorem carries (h : T.Rat) (hle : (P.act T).map X ≤ Y) :
    (P.hot u T).Carries (P.red u X) (P.red u Y) :=
  (P.sync h 0 0 u).carries hle

theorem sync_id (w w') :
    (P.can w).Sync (P.can w') P.obj.id u (P.loc u).id := by
  have h := P.sync D.rat_one w w' u
  rw [P.act_one,P.hot_one] at h
  exact h

omit [W.Sound] in
theorem sync_power (w w' d) :
    (P.can w).Sync (P.can w') (P.vert (D.pow u.1 d)) u (P.power u d) :=
  P.sync (D.rat_lift (D.rat_pow ..)) w w' u

@[simp] theorem power_zero : P.power u 0 = 1 := (P.flow u).zero

theorem power_add (x y) : P.power u (x+y) = P.power u x * P.power u y :=
  (P.flow u).add ..

theorem power_bijective (x) : Function.Bijective (P.power u x) :=
  ((P.flow u).iso x).bijective

theorem stable_red (h : P.Stable X) : (P.flow u).Stable (P.red u X) :=
  fun x => (P.sync_power u 0 0 x).carries (h _ x)


/-- Action on lattices of signed-cost power. -/
abbrev shift : ℝ → (P.loc u).Lat → (P.loc u).Lat := (P.flow u).shift

theorem shift_le {d L K} : P.shift u d L ≤ K ↔ (P.power u d).Sends L K :=
  (P.flow u).shift_le

theorem sends_shift (d L) : (P.power u d).Sends L (P.shift u d L) := (P.flow u).sends_shift ..

@[simp] theorem power_mem_shift (d L x) :
    P.power u d x ∈ P.shift u d L ↔ x ∈ L :=
  (P.flow u).act_mem_shift ..

theorem mem_shift (d L x) :
    x ∈ P.shift u d L ↔ P.power u (-d) x ∈ L := Iff.rfl

@[simp] theorem shift_zero (L) : P.shift u 0 L = L := (P.flow u).shift_zero L

theorem shift_add (d e L) : P.shift u (d+e) L = P.shift u d (P.shift u e L) :=
  (P.flow u).shift_add ..

theorem shift_down (d) (L : (P.loc u).Lat) (t) :
    P.shift u d (L.down t) = (P.shift u d L).down t :=
  (P.flow u).shift_down ..

theorem shift_mono (d) : Monotone (P.shift u d) := fun _ _ h _ hx => h hx

theorem shift_pos {d} (hd : 0 ≤ d) :
    P.shift u d (P.base u) ≤ P.base u := (P.shift_le u).mpr (P.pow_pos u hd)

theorem shift_lo (d) :
    P.shift u d (P.base u) ≤ (P.base u).down (s.lo u.1 d) :=
  (P.shift_le u).mpr (P.pow_lo u d)

theorem shift_hi (d) :
    (P.base u).down (-s.lo u.1 (-d)) ≤ P.shift u d (P.base u) := by
  have h := P.shift_mono u d (P.shift_lo u (-d))
  rw [← P.shift_add, add_neg_cancel, P.shift_zero, P.shift_down] at h
  simpa [Lat.down_down] using Lat.down_mono (-s.lo u.1 (-d)) h

theorem idx_shift (h : P.Stable X) (d L) :
    (P.red u X).idx L (P.shift u d L) = P.rate u X * d :=
  (P.flow u).idx_shift (P.stable_red u h) d L

theorem idx_shift_one (h : P.Stable X) (L) :
    (P.red u X).idx L (P.shift u 1 L) = P.rate u X := by rw [P.idx_shift u h, mul_one]

@[simp] theorem rate_bot : P.rate u ⊥ = 0 := by simp [rate,Flow.response]

theorem rate_kernel (h : P.Stable X) {L K}
    (hl : (P.power u 1).Sends L L) (hk : (P.power u 1).Sends K K)
    (hk' : K ≤ P.shift u 1 L) :
    len ((P.red u X).cut L K ⊓ ((P.power u 1).win hl hk).ker) = P.rate u X := by
  have e := (P.flow u).response_kernel (P.stable_red u h) hl hk hk'
  rw [W.unit, one_mul] at e
  exact e

theorem cal_bot : P.Cal ⊥ := ⟨P.stable_bot, by simp⟩


private theorem slope_test {a b : ℝ} (c : ℝ)
    (h : ∀ t, 0 ≤ t → a*t - c ≤ b*t) : a ≤ b := by
  by_contra! hn
  obtain ⟨t,ht⟩ := exists_gt (max (c/(a-b)) 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  linarith [(div_lt_iff₀ (by linarith : 0 < a-b)).mp h₁,h t h₂.le]

theorem rate_sub_bounds (hle : X ≤ Y) (hx : P.Stable X) (hy : P.Stable Y) :
    (len Y - len X)/s.b ≤ P.rate u Y - P.rate u X ∧
    P.rate u Y - P.rate u X ≤ (len Y - len X)/s.a := by
  have aux (d : ℝ) :
      (len Y - len X)*s.lo u.1 d ≤ (P.rate u Y - P.rate u X)*d := by
    have e := Sub.idx_mono (P.red_mono u hle) (P.shift_lo u d)
    rw [← (P.red u X).idx_add _ (P.base u),
        ← (P.red u Y).idx_add _ (P.base u),
        (P.red u X).idx_comm (Lat.down ..) (P.base u),
        (P.red u Y).idx_comm (Lat.down ..) (P.base u),
        Sub.idx_down, Sub.idx_down, P.idx_shift u hx, P.idx_shift u hy,
        P.rank_red, P.rank_red] at e
    linarith

  constructor <;> refine slope_test ((len Y - len X)*s.err u.1) (fun d hd => ?_)
  · specialize aux d
    rw [s.lo_pos _ hd] at aux
    exact le_trans (le_of_eq (by ring)) aux
  · specialize aux (-d)
    rw [s.lo_neg _ hd] at aux
    simp only [div_eq_mul_inv] at aux ⊢
    linarith

theorem rate_bounds (hx : P.Stable X) :
    len X/s.b ≤ P.rate u X ∧ P.rate u X ≤ len X/s.a := by
  simpa using P.rate_sub_bounds u bot_le P.stable_bot hx

theorem rate_mono (hle : X ≤ Y) (hx : P.Stable X) (hy : P.Stable Y) :
    P.rate u X ≤ P.rate u Y :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (len_mono hle)) s.pos'.le).trans
    (P.rate_sub_bounds u hle hx hy).1)

theorem rate_nonneg (hx : P.Stable X) : 0 ≤ P.rate u X := by
  simpa using P.rate_mono u bot_le P.stable_bot hx


@[fun_prop] theorem continuous_rate : Continuous (P.rate u) :=
  (P.can 0).continuous_idx_red ..

theorem closed_cal : IsClosed {X | P.Cal X} := by
  have eq : {X | P.Cal X} =
      {X | P.Stable X} ∩ ⋂ u, {X | P.rate u X = s.rate * len X} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.stable,h.eq⟩, fun h => ⟨h.1,h.2⟩⟩
  rw [eq]
  exact P.closed_stable.inter (isClosed_iInter fun u =>
    isClosed_eq (P.continuous_rate u) (continuous_const.mul continuous_len))

end Board
end OAI.NumberTheory.ShaFiniteness
