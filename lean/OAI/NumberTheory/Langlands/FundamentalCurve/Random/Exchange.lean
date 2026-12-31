module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Instrument.Good.Symmetric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Likely

/-!
# Independent samples in the finite test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Finset Function Filter Topology
open scoped RankMetric BigOperators

variable {T L H J : Type} [CompleteLattice L]
  {σ ρ : J → T}

def pins (F : J → L) (σ : J → T) (x : T) : L :=
  ⨅ (j : J) (_ : σ j = x), F j

lemma pins_le (F : J → L) (σ : J → T) (j : J) :
    pins F σ (σ j) ≤ F j := iInf₂_le_of_le j rfl le_rfl

lemma pins_change (F : J → L) (j : J) (e : ∀ i, i ≠ j → σ i = ρ i)
    {x} (hx : x ≠ ρ j) :
    pins F σ x ≤ pins F ρ x := by
  refine le_iInf₂ fun i hi ↦ ?_
  have : i ≠ j := by rintro rfl; exact hx hi.symm
  exact iInf₂_le_of_le i ((e i this).trans hi) le_rfl

variable [AddCommGroup T] [Ranked L] [CutOK L]

namespace Instrument.Good
variable {I : Instrument T L H} (good : I.Good)
include good

lemma mass_change (F : J → L) (h) (j : J) (e : ∀ i, i ≠ j → σ i = ρ i) :
    I.mass h (pins F σ) - I.mass h (pins F ρ) ≤ rk (⊤ : L) := by
  have b := good.charge h (pins F σ) (pins F ρ) {ρ j} fun _ hx ↦
    pins_change F j e (by simpa using hx)
  rw [sum_singleton, gap_eq] at b
  exact sub_le_iff_le_add'.mpr (b.trans (add_le_add le_rfl
    ((sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top))))

omit [CutOK L] in
lemma read_change (F : J → L) {h k} (hw : I.wt h + 3 ≤ I.wt k)
    (j : J) (e : ∀ i, i ≠ j → σ i = ρ i) :
    I.read h (pins F σ) (σ j) ≤ I.read k (pins F ρ) (σ j) ⊓ F j := by
  refine le_inf ?_ ((good.read_le _ _ _).trans (pins_le ..))
  classical
  by_cases n : σ j = ρ j
  · have : σ = ρ := funext fun i ↦ if h : i = j then h ▸ n else e i h
    subst ρ
    exact good.read_compare (by omega) _ _
  obtain ⟨w, step⟩ := good.exists_succ h (ρ j)
  have := step.wt
  have le : set (pins F σ) (ρ j) ⊥ ≤ pins F ρ := by
    intro x
    by_cases he : x = ρ j
    · simp [he]
    rw [set_other he]; exact pins_change F j e he
  refine le_trans ?_ (good.read_compare (h:=w) (by omega) _ _)
  refine le_trans ?_ (good.read_mono w le _)
  rw [good.read_off step _ n]
  exact good.read_mono h (le_set le_rfl le_top) _

end Instrument.Good
variable [Fintype J] (F : J → L)

def score (a : L) : ℝ := ∑ j, rk (a ⊓ F j)

omit [CutOK L] in
lemma score_mono : Monotone (score F) :=
  fun _ _ h ↦ sum_le_sum fun _ _ ↦ rk_mono (inf_le_inf_right _ h)

lemma score_nn (a : L) : 0 ≤ score F a := sum_nonneg fun _ _ ↦ rk_nonneg _

omit [CutOK L] in
lemma score_bd (a : L) : score F a ≤ Fintype.card J * rk (⊤ : L) := by
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ ↦ rk_mono le_top

omit [CutOK L] in
lemma score_bonus : Bonus (score F) where
  cont := by
    let := Ranked.metricSpace L
    exact continuous_finsetSum _ fun _ _ ↦ continuous_rk.comp (continuous_id.inf continuous_const)
  super := by
    intro x y
    unfold score
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ supermodular_rk_inf _ _ _
  bd := ⟨_, score_bd F⟩

variable [Infinite T]

lemma Instrument.Good.mass_lower {I : Instrument T L H} (good : I.Good)
    (inj : Injective σ) (h a) :
    I.degree a ≤ ↑(I.mass h (fun x ↦ pins F σ x ⊓ a) -
      (I.wt h - (Fintype.card J : ℝ)) * rk a - score F a) := by
  refine (good.degree_le h _).trans (EReal.coe_le_coe_iff.mpr ?_)
  let Z x := pins F σ x ⊓ a
  have b := good.charge h (fun _ ↦ a) Z (univ.map ⟨σ, inj⟩) fun x hx ↦ by
    refine le_inf (le_iInf₂ fun j e ↦ False.elim (hx (mem_map.mpr ⟨j, mem_univ _, e⟩))) le_rfl
  rw [sum_map] at b
  have term (j : J) :
      gap (I.read h (fun _ ↦ a) (σ j)) (Z (σ j)) ≤ rk a - rk (a ⊓ F j) := by
    refine (gap_mono_left (good.read_le h _ _) _).trans_eq ?_
    have : Z (σ j) = a ⊓ F j := by simp [Z, pins, inj.eq_iff, inf_comm]
    rw [this, gap, ← inf_assoc, inf_idem]
  have b' := b.trans (add_le_add le_rfl (sum_le_sum fun j _ ↦ term j))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at b'
  unfold Instrument.balance score
  dsimp [Z] at b'
  linarith only [b']

namespace Instrument
variable (I : Instrument T L H) [DecidableEq J] [Fact (IsAddTorsion T)]

def pot (h : H) (s : Finset T) : ℝ :=
  𝔼 σ : J → batch s, 𝔼 x : batch s, score F (I.read h (pins F (toss σ)) x)

def cost (h : H) (σ : J → T) : ℝ :=
  ∑ j, rk (I.read h (pins F σ) (σ j))

def mean (h : H) (s : Finset T) : ℝ :=
  𝔼 σ : J → batch s, I.mass h (pins F (toss σ))

omit [Infinite T] in
lemma pot_nn (h s) : 0 ≤ I.pot F h s :=
  expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ score_nn ..

omit [CutOK L] [Infinite T] in
lemma pot_bd (h s) : I.pot F h s ≤ Fintype.card J * rk (⊤ : L) :=
  expect_le univ_nonempty fun _ _ ↦ expect_le univ_nonempty fun _ _ ↦ score_bd ..

namespace Good
variable {I} (good : I.Good)
include good

omit [Infinite T] [CutOK L] in
lemma cost_le {h k} (hw : I.wt h + 3 ≤ I.wt k) (s) :
    (𝔼 σ : J → batch s, I.cost F h (toss σ)) ≤ I.pot F k s := by
  unfold cost pot score
  simp_rw [expect_sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← exchange j (fun σ y ↦ rk (I.read k (pins F (toss σ)) y.val ⊓ F j))]
  refine expect_le_expect fun σ _ ↦ le_expect univ_nonempty fun y _ ↦ rk_mono ?_
  exact good.read_change F hw j (fun i hi ↦ by simp [toss, hi])

lemma mean_step {h k} (hw : I.wt h + 3 ≤ I.wt k) {r ε : ℝ}
    (bound : ∀ a, I.degree a ≤
      ↑(r - score F a - (I.wt h + 1 - (Fintype.card J : ℝ)) * rk a))
    (hε : 0 < ε) :
    ∀ᶠ s in atTop, I.mean F h s + I.pot F h s ≤ r + ε + I.pot F k s := by
  let C := I.mass h ⊤ + Fintype.card J * rk (⊤ : L) - r
  have error : ∀ᶠ s : Finset T in atTop,
      C * fail (fun σ : J → batch s ↦ Injective (toss σ)) ≤ ε / 2 := by
    have t := usual_inj (T:=T) (J:=J)
    unfold Usual at t
    exact (t.const_mul C).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [error, good.sym_test (h:=h) (a:=⊥) (b:=⊤) (n:=Fintype.card J)
    (p:=0) (r:=r) (score_bonus F) (score_mono F) (by simp)
    (fun c _ ↦ by simpa using bound c) (half_pos hε)] with s he hs
  have one (σ : J → T) :
      I.mass h (pins F σ) + (𝔼 x : batch s, score F (I.read h (pins F σ) x)) ≤
        (r + ε / 2) + I.cost F h σ + C * bad (Injective σ) := by
    by_cases hi : Injective σ
    · specialize hs (pins F σ) (fun _ ↦ ⟨bot_le, le_top⟩) (univ.map ⟨σ, hi⟩) (by simp)
      rw [bad_true hi, mul_zero, add_zero]
      have : I.mass h (fun _ ↦ ⊥) = 0 := good.mass_bot h
      simpa [defect, this, cost, gap] using hs
    · rw [bad_false hi, mul_one]
      have nonneg : 0 ≤ I.cost F h σ := sum_nonneg fun _ _ ↦ rk_nonneg _
      refine le_trans (add_le_add (good.mass_mono h le_top)
        (expect_le univ_nonempty fun _ _ ↦ score_bd ..)) ?_
      dsimp [C]
      linarith only [nonneg, hε]
  have avg := expect_le_expect fun (σ : J → batch s) (_ : σ ∈ univ) ↦ one (toss σ)
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
    ← mul_expect] at avg
  refine (avg.trans (add_le_add (add_le_add le_rfl (good.cost_le F hw s)) he)).trans ?_
  linarith only

/-- Expected mass bound by a rounded profit a bit above the corresponding twist
plus telescoping loss. -/
lemma mean_le (h) {ℓ : ℕ} (hℓ : 0 < ℓ) {r ε : ℝ}
    (bound : ∀ a, I.degree a ≤
      ↑(r - score F a - (I.wt h + 3 * (ℓ : ℝ) - Fintype.card J) * rk a))
    (hε : 0 < ε) :
    ∀ᶠ s in atTop, I.mean F h s ≤
      r + ε + (Fintype.card J * rk (⊤ : L)) / ℓ := by
  let k (i : ℕ) := I.center (I.wt h + 1 + 3 * i)
  have wk (i) : I.wt (k i) = I.wt h + 1 + 3 * i := good.wt_center _
  have events : ∀ᶠ s in atTop, ∀ i ∈ range ℓ,
      I.mean F h s - (r + ε) ≤ I.pot F (k (i + 1)) s - I.pot F (k i) s := by
    rw [eventually_all_finset]
    intro i hi
    have le : (I.wt (k i) : ℝ) + 1 ≤ I.wt h + 3 * (ℓ : ℝ) := by
      rw [wk]
      have : (i : ℝ) + 1 ≤ ℓ := by exact_mod_cast (mem_range.mp hi)
      push_cast; linarith
    have e := good.mean_step F (h:=k i) (k:=k (i + 1)) (r:=r)
      (by rw [wk, wk]; omega) (fun a ↦ (bound a).trans (EReal.coe_le_coe_iff.mpr
        (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (sub_le_sub_right le _) (rk_nonneg _)) _))) hε
    filter_upwards [e] with s hs
    have hm : I.mean F h s ≤ I.mean F (k i) s :=
      expect_le_expect fun _ _ ↦ good.mass_grows (by rw [wk]; omega) _
    linarith only [hs, hm]
  filter_upwards [events] with s hs
  have b := sum_le_sum hs
  rw [sum_const, card_range, nsmul_eq_mul,
    sum_range_sub (fun i ↦ I.pot F (k i) s)] at b
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), mul_comm]
  exact b.trans ((sub_le_self _ (I.pot_nn ..)).trans (I.pot_bd ..))
