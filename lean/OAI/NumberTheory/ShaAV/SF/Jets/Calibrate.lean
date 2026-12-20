module

public import OAI.NumberTheory.ShaAV.SF.Jets.Clear
public import OAI.NumberTheory.ShaAV.SF.Jets.Transmit

/-!
# Calibrating cleared tests

Apply graded clearing to the center and probe tests, respectively,
and assemble matrix families for all levels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Filter Schedule

variable {K : Amb} [NumberField K]

section
variable {ι : Type} {j : ℕ} {b : ℝ}

lemma Cost.quote {M : Matrix ι ι K} {N : Matrix ι ι ℂ} (h : Cost N (j * b))
    (hc : Copy M N) (hj : (0 : ℝ) < j) :
    (Token.zero K).Quote j (fun _ => (0 : Fin 1)) M b := by
  obtain ⟨f,hf,h0,hb,h⟩ := h.tag hc
  refine ⟨_,hf.const_mul (j : ℝ)⁻¹,fun w => mul_nonneg (by positivity) (h0 w),?_,?_⟩
  · rwa [asum_const_mul, inv_mul_le_iff₀ hj]
  · intro w x y
    simpa [Token.weight,hj.ne'] using h w x y

lemma SlopedCost.quote [DecidableEq ι] [Fintype ι] {k : ℕ}
    {slope} {M : Matrix (ι × Fin k) (ι × Fin k) K}
    {N : Matrix ι ι (PowerSeries ℂ)}
    (h : SlopedCost j slope N b) (hc : Copy M (Jet.press k N)) {t : Token K}
    (ht : ∀ w, ¬ t.fast (place K w) → slope w = 0) :
    t.Quote j Prod.snd M b := by
  obtain ⟨hs,hs0,f,hf,h0,hb,h⟩ := h
  refine ⟨_,hf.add hs,fun w => add_nonneg (h0 w) (hs0 w), (asum_add ..).trans_le hb,?_⟩
  intro w x y
  rw [hc x y,Jet.press_coeff]
  split
  next hle =>
    refine (h ..).trans ?_
    rw [Real.exp_le_exp,Token.weight]
    split
    · rw [add_sub_assoc, ← Nat.cast_sub hle]
      linarith only [mul_nonneg (Nat.cast_nonneg (y.2.val - x.2.val)) (h0 w),
        mul_nonneg (Nat.cast_nonneg j) (hs0 w)]
    next hv => simp [ht w hv]
  · simp [Real.exp_nonneg]

end

variable {u : ParamV} {d : ℕ}

/-- Sufficiently large scale for a fixed token. -/
structure Late (t : Token K) (j : ℕ) : Prop where
  one : (1 : ℝ) ≤ j
  coin : t.coin.deg ≤ j
  cost : overhead K ≤ j

lemma eventually_late (t : Token K) : ∀ᶠ j in atTop, Late t j := by
  have h (a : ℝ) : ∀ᶠ j : ℕ in atTop, a ≤ j :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  filter_upwards [h 1,h t.coin.deg,h (overhead K)] with j h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

namespace Late

variable {t : Token K} {j : ℕ} (h : Late t j)
include h

lemma pos : (0 : ℝ) < j := one_pos.trans_le h.one

lemma pos' : 0 < j := by exact_mod_cast h.pos

lemma slack {a b : ℝ} (hab : 4 + b ≤ a) :
    2 * t.coin.deg + 2 * overhead K ≤ j * (a - b) := by
  have h₀ : 4 ≤ a - b := by linarith only [hab]
  linarith only [h.coin,h.cost,mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg j)]

lemma tor_loc :
    2 * (((j : ℝ) + 1) * u.L^900 + t.coin.deg) + 2 * overhead K
      ≤ j * u.L^3505 - j * u.L^3500 := by
  money only [h.one,h.coin,h.cost]

lemma formal_loc {k : ℕ} (hk : (k : ℝ) ≤ formalTauV u j) :
    2 * (((j : ℝ) + k) * (u.L^2 / 4) + t.coin.deg) + 2 * overhead K
      ≤ formalTauV u j * u.L^5 - formalTauV u j := by
  have hj : (j : ℝ) ≤ formalTauV u j := by
    unfold formalTauV
    money only [h.one]
  money only [h.one,h.coin,h.cost,hk,hj]

lemma tor_cost :
    2 * (((j : ℝ) + 1) * u.L^900 + t.coin.deg) + overhead K ≤ j * u.L^1000 := by
  money only [h.one,h.coin,h.cost]

lemma formal_cost {k : ℕ} :
    2 * (((j : ℝ) + k) * (u.L^2 / 4) + t.coin.deg) + k * overhead K
      ≤ ((j : ℝ) + k) * (u.L^2 + overhead K) := by
  have hm : 4 ≤ u.L^2 := by money only
  linarith only [h.coin,mul_nonneg (Nat.cast_nonneg j) (overhead_nn (K := K)),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j),mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u.L)]

end Late

def Unscale {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ) (M N : Matrix ι ι K) : Prop :=
  ∃ L R, Scaling b L ∧ Scaling b R ∧ M = L * N * R

variable [IsGalois ℚ K] {A : ArenaV u K}

namespace Table
variable [NeZero d] (T : Table A d)

def TorTest (j : ℕ) (v : u.Γ) (N : Matrix (CoordV u d j) (CoordV u d j) K) : Prop :=
  TorGoodV A d j v N ∧ Unscale (j * u.L^1000) (T.stem (T.tor v) j) N

def FormalTest (j k : ℕ) (e : Fin u.dim)
    (N : Matrix (LeafV u d j k) (LeafV u d j k) K) : Prop :=
  FormalGoodV A d j k N ∧
    Unscale (((j : ℝ) + k) * (u.L^2 + overhead K)) (T.forward 0 (T.axis e) j k) N

lemma tor_test (hd : d < u.D) :
    ∀ᶠ j in atTop, ∀ v, ∃ N, T.TorTest j v N := by
  filter_upwards [T.runs,T.solid.tor hd,T.loc,eventually_late (Token.zero K)]
    with j hj ht hl late v
  have hc := hj.stem_copy (T.site_tor v)
  have ho : Ordered (fun _ => (0 : Fin 1)) (T.stem (T.tor v) j) := fun _ _ _ => le_rfl
  obtain ⟨s⟩ := ((ht v).quote hc late.pos).schedule late.pos' ho
  refine ⟨s.clear,⟨Matrix.rank_of_isUnit _ (s.clear_unit (hj.stem_unit (T.site_tor v))),
    s.integral,?_,?_⟩,?_⟩
  · simpa using s.bound ho (b := u.L^1000) (by money only) (late.slack (by money only))
  · exact s.localizes hc (hl.tor hd v) (by simpa using late.tor_loc (u := u))
  · exact s.scaling (by simpa using late.tor_cost (u := u))

lemma formal_test (hd : d = u.D) :
    ∀ᶠ j in atTop, ∀ k e, ∃ N, T.FormalTest j k e N := by
  obtain ⟨slope,h⟩ := T.solid.formal hd
  have hs : WFinite slope := by
    obtain ⟨_,hj⟩ := h.exists
    exact (hj 0).1
  obtain ⟨t,ht⟩ := Token.for_slope (K := K) hs
  filter_upwards [T.runs,h,T.loc,eventually_late t] with j hj h hl late k e
  have hc := hj.forward_copy T.zero (T.axis e) k
  have ho : Ordered Prod.snd (T.forward 0 (T.axis e) j k) := hj.forward_tri T.zero (T.axis e) k
  obtain ⟨s⟩ := ((h e).quote hc ht).schedule late.pos' ho
  refine ⟨s.clear,⟨Matrix.rank_of_isUnit _ (s.clear_unit (hj.forward_unit T.zero _ _)),
    s.integral,?_,?_,?_⟩,s.scaling late.formal_cost⟩
  · exact s.bound ho (by money only) (late.slack (by money only))
  · intro x y hxy
    exact not_ne_iff.mp fun hn => hxy.not_ge (s.clear_ordered ho x y hn)
  · exact fun hk => s.localizes hc (hl.formal hd e k hk) (late.formal_loc hk)

end Table

namespace Directory
variable (B : Directory A)

def tor (d j : ℕ) (v : u.Γ) : Matrix (CoordV u d j) (CoordV u d j) K :=
  Classical.epsilon (fun N => ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).TorTest j v N)

def formal (d j k : ℕ) (e : Fin u.dim) : Matrix (LeafV u d j k) (LeafV u d j k) K :=
  Classical.epsilon (fun N => ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).FormalTest j k e N)

lemma tor_spec [NeZero d] (hd : d ∣ u.D) (hlt : d < u.D) :
    ∀ᶠ j in atTop, ∀ v, (B d hd).TorTest j v (B.tor d j v) := by
  filter_upwards [(B d hd).tor_test hlt] with j h v
  obtain ⟨N,hN⟩ := h v
  have hs : ∃ N, ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).TorTest j v N :=
    ⟨N,fun _ => hN⟩
  exact Classical.epsilon_spec hs hd

lemma formal_spec [NeZero d] (hd : d ∣ u.D) (he : d = u.D) :
    ∀ᶠ j in atTop, ∀ k e, (B d hd).FormalTest j k e (B.formal d j k e) := by
  filter_upwards [(B d hd).formal_test he] with j h k e
  obtain ⟨N,hN⟩ := h k e
  have hs : ∃ N, ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).FormalTest j k e N :=
    ⟨N,fun _ => hN⟩
  exact Classical.epsilon_spec hs hd

theorem calibration : ∃ J, B.Matches J := by
  let J : ArchKitV A := {
    tor := B.tor
    formal := B.formal
    tor_good _ _ hd hlt := (B.tor_spec hd hlt).mono fun _ h _ v => (h v).1
    formal_good := (B.formal_spec dvd_rfl rfl).mono fun _ h _ k e => (h k e).1
  }
  refine ⟨J,?_⟩
  intro d _ hd
  exact ⟨fun hlt => ⟨_,(B.tor_spec hd hlt).mono fun _ h v => (h v).2⟩,
    fun he => ⟨_,(B.formal_spec hd he).mono fun _ h k e => (h k e).2⟩⟩

end Directory
end OAI.NumberTheory.ShaFiniteness.Jets.Raw
