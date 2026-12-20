module

public import OAI.NumberTheory.ShaFiniteness.Green.Asum
public import OAI.NumberTheory.RankCircuits.Place.Divisor

/-!
# Divisor budgets for graded clearing

For a triangular matrix at scale `j`, with row and column indices carrying
degrees (here: reverse degrees) from `0` to `k-1`, raw entries will satisfy
a log-growth bound of `(j + y - x) * f` where `x` and `y` are the degrees.
We produce **row plus column** divisor budgets. We cannot just round
a fractional budget to the next available log-value independently
everywhere: the matrix might have small growth allowance per degree at
a large prime, with expense concentrated on high shifts where the
allowance accumulates.

Thus we ask in addition that away from a fixed set of finite primes the
bound is simply `j * f`, independent of shift (the geometric construction
allows this because only fixed slope costs are needed). At those places
we use a row budget independent of degree and no column budget; the
maximal needed value is already realized. At the other places we can round
budgets up with total cost bounded independently of scale. To make
budgets descend to the given coefficient field we use the minimal
nonnegative rate allowed by the entries, not the input rate itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Divisor Real Filter Classical

variable {ι : Type} {K : Amb} [NumberField K]

/-- Triangular support for the degree index. -/
def Ordered {k : ℕ} (p : ι → Fin k) (M : Matrix ι ι K) : Prop :=
  ∀ x y, M x y ≠ 0 → p x ≤ p y
variable {j k : ℕ}

/-- A graded clearing schedule with controlled total height. -/
structure Schedule (j : ℕ) (p : ι → Fin k) (M : Matrix ι ι K) (B H : ℝ) where
  row : Fin k → Divisor K
  col : Fin k → Divisor K
  cost : ∀ x y, (row (p x) + col (p y)).Cost (M x y)
  rate : ∀ v : Arch K, ∃ a : ℝ, 0 ≤ a ∧ ∀ x y,
    ((j : ℝ) + y.val - x.val) * a = (row x + col y) (.arch v)
  deg : ∀ x y, x ≤ y → (row x + col y).deg ≤ ((j : ℝ) + y.val - x.val) * B + 2*H
  cap : Divisor K
  cap_nonneg : 0 ≤ cap
  cap_deg : cap.deg ≤ ((j : ℝ) + k) * B + H
  cap_row : ∀ i, -cap ≤ row i ∧ row i ≤ cap
  cap_col : ∀ i, -cap ≤ col i ∧ col i ≤ cap

/-- Specify a fixed nonnegative divisor, zero at infinity,
positive on finite places allowed degree-dependent costs. -/
structure Token (K : Amb) [NumberField K] where
  coin : Divisor K
  nonneg : 0 ≤ coin
  infinity : ∀ v, coin (.arch v) = 0

namespace Token
variable (T : Token K)

def fast : Place K → Prop
  | .arch _ => True
  | .fin v => 0 < T.coin (.fin v)

lemma fast_congr {v w : Place K} (e : v.abs = w.abs) : T.fast v ↔ T.fast w := by
  cases v <;> cases w
  · rfl
  · exact (arch_fin_ne _ _ e).elim
  · exact (arch_fin_ne _ _ e.symm).elim
  · simp only [fast,T.coin.consistent e]

def weight (j : ℕ) (i l : Fin k) (v : Place K) : ℝ :=
  if T.fast v then (j : ℝ) + l.val - i.val else j

/-- Graded bound at all worlds, with stronger bound at slow places. -/
def Quote (j : ℕ) (p : ι → Fin k) (M : Matrix ι ι K) (B : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ B ∧
    ∀ w x y, w.v (M x y) ≤ exp (T.weight j (p x) (p y) (place K w) * f w)

lemma weight_pos (hj : 0 < j) {i l : Fin k} (h : i ≤ l) (v : Place K) :
    0 < T.weight j i l v := by
  have : (i.val : ℝ) ≤ l.val := by exact_mod_cast h
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  unfold weight
  split <;> linarith

/-- An admissible schedule of rates on the coefficient field. -/
structure Rate (j : ℕ) where
  val : Place K → ℝ
  nonneg : ∀ v, 0 ≤ val v
  finite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w}, v.abs = w.abs → val v = val w
  slow : ∀ v, ¬ T.fast (.fin v) → ∃ x : K, ‖v.2 x‖ = exp (j * val (.fin v))

variable {T} {p : ι → Fin k} {M : Matrix ι ι K} {B : ℝ}

lemma Quote.rate [Fintype ι] (h : T.Quote j p M B) (hj : 0 < j) (ho : Ordered p M) :
    ∃ g : T.Rate j, asum (fun w => g.val (place K w)) ≤ B ∧
      ∀ x y v, v.abs (M x y) ≤ exp (T.weight j (p x) (p y) v * g.val v) := by
  obtain ⟨f,hf,h0,hB,h⟩ := h
  let ratio (v : Place K) (u : Option (ι × ι)) :=
    u.elim 0 (fun (x,y) => prin (M x y) v / T.weight j (p x) (p y) v)
  let g v := Finset.univ.sup' Finset.univ_nonempty (ratio v)
  have nn v : 0 ≤ g v := Finset.le_sup' (ratio v) (Finset.mem_univ none)
  have bound w : g (place K w) ≤ f w := by
    apply Finset.sup'_le
    rintro (_|⟨x,y⟩) -
    · exact h0 w
    change prin _ _ / _ ≤ _
    rcases eq_or_ne (M x y) 0 with hz|hz
    · simpa [hz] using h0 w
    rw [div_le_iff₀' (T.weight_pos hj (ho x y hz) _), prin_apply,
      log_le_iff_le_exp ((place K w).abs.pos hz), place_abs]
    exact h ..
  have fin : ∀ᶠ v in cofinite, g v = 0 := by
    rw [cofinite_place_iff]
    filter_upwards [hf.fin] with q hq e
    exact le_antisymm ((bound (.fin e)).trans_eq (hq e)) (nn _)
  refine ⟨⟨g,nn,fin,?_,?_⟩,(asum_mono (.place fin) hf bound).trans hB,?_⟩
  · intro v w he
    refine Finset.sup'_congr _ rfl ?_
    rintro (_|⟨x,y⟩) -
    · rfl
    · simp [ratio,prin_apply,weight,T.fast_congr he,he]
  · intro v hv
    unfold g
    obtain ⟨u,-,hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ratio (.fin v))
    rw [hu]
    rcases u with _|⟨x,y⟩
    · exact ⟨1,by simp [ratio]⟩
    have hnj : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    simp only [ratio,Option.elim,weight,if_neg hv,mul_div_cancel₀ _ hnj]
    exact (prin _).realized v
  · intro x y v
    rcases eq_or_ne (M x y) 0 with hz|hz
    · rw [hz,map_zero]; exact exp_nonneg _
    rw [← log_le_iff_le_exp (v.abs.pos hz), ← div_le_iff₀' (T.weight_pos hj (ho x y hz) v)]
    exact Finset.le_sup' (ratio v) (Finset.mem_univ (some (x,y)))

def tick (c x : ℝ) : ℝ :=
  if c = 0 then x else ⌈x/c⌉ * c

private lemma tick_lower {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : x ≤ tick c x := by
  unfold tick; split
  · exact le_rfl
  · rw [← div_le_iff₀ (lt_of_le_of_ne' hc ‹_›)]
    exact Int.le_ceil _

private lemma tick_upper {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : tick c x ≤ x + c := by
  unfold tick; split
  · exact le_add_of_nonneg_right hc
  · have hp := lt_of_le_of_ne' hc ‹_›
    rw [← le_div_iff₀ hp, add_div, div_self hp.ne']
    exact (Int.ceil_lt_add_one _).le

private lemma tick_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (tick c) := by
  intro x y h
  unfold tick; split
  · exact h
  · gcongr

namespace Rate
variable (g : T.Rate j)

/-- Ideal budget for a row (or column). At a slow place the entire
budget is allotted to the row. -/
def ideal (b : Bool) (a : ℝ) (v : Place K) : ℝ :=
  if T.fast v then a * g.val v else if b then j * g.val v else 0

def purse (b : Bool) (a : ℝ) : Divisor K where
  val v := tick (T.coin v) (g.ideal b a v)
  cofinite := by
    filter_upwards [T.coin.cofinite,g.finite] with v hc hg
    simp [tick,ideal,hc,hg]
  consistent := by
    intro v w he
    simp only [ideal,T.coin.consistent he,g.consistent he,T.fast_congr he]
  realized := by
    intro v
    unfold tick
    by_cases h : T.coin (.fin v) = 0
    · have hs : ¬ T.fast (.fin v) := by simp [fast,h]
      simp only [if_pos h,ideal,if_neg hs]
      cases b
      · exact ⟨1,by simp⟩
      · exact g.slow v hs
    · simp only [if_neg h,← zsmul_eq_mul,← zsmul_apply]
      exact Divisor.realized _ _

lemma lower (b a v) : g.ideal b a v ≤ g.purse b a v :=
  tick_lower (T.nonneg v) _

lemma upper (b a v) : g.purse b a v ≤ g.ideal b a v + T.coin v :=
  tick_upper (T.nonneg v) _

lemma infinity (b a v) : g.purse b a (.arch v) = a * g.val (.arch v) := by
  simp [purse,tick,ideal,T.infinity,fast]

lemma pair (i l : Fin k) (v : Place K) :
    g.ideal true ((j : ℝ) - i.val) v + g.ideal false l.val v =
      T.weight j i l v * g.val v := by
  simp only [ideal,weight]
  split
  · ring
  · simp

lemma cap (b) {c a : ℝ} (h₁ : -c ≤ a) (h₂ : a ≤ c) :
    -(g.purse true c) ≤ g.purse b a ∧ g.purse b a ≤ g.purse true c := by
  constructor
  · intro v
    rw [Divisor.neg_apply]
    apply le_trans (neg_le_neg (g.lower ..))
    apply le_trans _ (g.lower ..)
    have hv := g.nonneg v
    simp only [ideal]
    split
    · rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right h₁ hv
    · have h : 0 ≤ j * g.val v := by positivity
      cases b <;> simp <;> linarith only [h]
  · intro v
    apply tick_mono (T.nonneg v)
    have hv := g.nonneg v
    simp only [ideal]
    split
    · exact mul_le_mul_of_nonneg_right h₂ hv
    · cases b <;> simp
      positivity

private lemma asum_deg (D : Divisor K) :
    asum (fun w => D (place K w)) = D.deg :=
  asum_spec K _ D.cofinite

lemma deg_le (hg : asum (fun w => g.val (place K w)) ≤ B)
    {a z : ℝ} (ha : 0 ≤ a) (D : Divisor K)
    (h : ∀ v, D v ≤ a * g.val v + z * T.coin v) :
    D.deg ≤ a * B + z * T.coin.deg := by
  rw [← asum_deg]
  apply (asum_mono (.place D.cofinite)
    (((WFinite.place g.finite).const_mul a).add
     ((WFinite.place T.coin.cofinite).const_mul z)) (fun w => h (place K w))).trans
  rw [asum_add,asum_const_mul,asum_const_mul,asum_deg]
  gcongr

end Rate

theorem Quote.schedule [Fintype ι] (h : T.Quote j p M B) (hj : 0 < j) (ho : Ordered p M) :
    Nonempty (Schedule j p M B T.coin.deg) := by
  obtain ⟨g,hg,h⟩ := h.rate hj ho
  let c := (j : ℝ) + k
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨⟨fun i => g.purse true ((j : ℝ) - i.val), fun l => g.purse false l.val,
    ?_, ?_, ?_, g.purse true c, ?_, ?_, ?_, ?_⟩⟩
  · intro x y v
    apply (h x y v).trans
    rw [exp_le_exp,← g.pair]
    exact add_le_add (g.lower ..) (g.lower ..)
  · intro v
    refine ⟨_,g.nonneg (.arch v),fun i l => ?_⟩
    rw [Divisor.add_apply,g.infinity,g.infinity]
    ring
  · intro i l hil
    have ha : (j : ℝ) ≤ (j : ℝ) + l.val - i.val := by
      linarith only [show (i.val : ℝ) ≤ l.val by exact_mod_cast hil]
    refine g.deg_le hg ((Nat.cast_nonneg _).trans ha) _ (fun v => ?_)
    rw [Divisor.add_apply]
    apply (add_le_add (g.upper ..) (g.upper ..)).trans
    rw [add_add_add_comm,g.pair,two_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right _ (g.nonneg v)) le_rfl
    unfold weight; split <;> trivial
  · intro v
    apply le_trans _ (g.lower ..)
    have hv := g.nonneg v
    simp only [Divisor.zero_apply,Rate.ideal,↓reduceIte]
    split <;> positivity
  · rw [← one_mul T.coin.deg]
    refine g.deg_le hg hc _ (fun v => ?_)
    rw [one_mul]
    apply (g.upper ..).trans
    refine add_le_add ?_ le_rfl
    simp only [Rate.ideal,↓reduceIte]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (g.nonneg v)
  · intro i
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast i.isLt.le
    apply g.cap <;> unfold c <;> linarith
  · intro i
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast i.isLt.le
    apply g.cap <;> unfold c <;> linarith

def zero (K : Amb) [NumberField K] : Token K :=
  ⟨0,le_rfl,fun _ => rfl⟩

lemma deg_nonneg (T : Token K) : 0 ≤ T.coin.deg := by
  simpa using deg_mono T.nonneg

/-- One token suffices for a fixed adèlic slope. -/
lemma for_slope {f : World → ℝ} (h : WFinite f) :
    ∃ T : Token K, ∀ w, ¬ T.fast (place K w) → f w = 0 := by
  have hs : Set.Finite {p | ∀ e : ℂ ≃+* Cp p, f (.fin e) = 0}ᶜ := h.fin
  let n := ∏ p ∈ hs.toFinset, p.val
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.prop.ne_zero
  refine ⟨⟨bill (n : K)⁻¹,bill_nonneg _,?_⟩,?_⟩
  · intro v
    rw [bill_inv,bill_natCast,Divisor.sub_apply,arch_arch,prin_apply]
    simp
  · rintro (e | @⟨p,e⟩) hw
    · exact (hw trivial).elim
    by_contra he
    have hp : p.val ∣ n :=
      Finset.dvd_prod_of_mem _ (hs.mem_toFinset.mpr (fun hz => he (hz e)))
    apply hw
    change 0 < bill (n : K)⁻¹ (.fin _)
    rw [bill_inv,bill_natCast,Divisor.sub_apply,arch_fin,prin_apply,sub_pos]
    apply log_neg ((Place.fin _).abs.pos (Nat.cast_ne_zero.mpr hn))
    rwa [Place.fin_abs,map_natCast,cp_norm_nat_lt]

end Token
end OAI.NumberTheory.ShaFiniteness.Jets.Raw
