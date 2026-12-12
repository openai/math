module

public import OAI.NumberTheory.Transcendence.Curves.RCost.Standard
public import OAI.NumberTheory.Transcendence.Curves.RCost.StandardDetection
import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic
import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact

/-!
# Many short sections — growing twists and one change of model

Here we assemble `Standard`. We use Minkowski twice:

* For small twist, to convert determinant cost into a low-height basis.
  Growing twists then have enough low-height sections from these:
  the bundle is generated, and spectral gauges do not increase under
  multiplication by the variable. We also have an absolute lower
  bound on heights, so we control total cost.
* For large twist, after *changing the gauge* at p, to convert total
  cost into a large independent set of short sections. We only need a
  uniform lower bound on heights for the changed gauge; this is where
  the "leading nonzero coordinate" clause is used.

All estimates in passage to large twist are uniform in the relevant
packet size and defect after an initial threshold. No assumption
limiting the growth of the twist as a function of m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Arith Gauge Cover MumfordTate.F MumfordTate.L Real Filter
open Module (Basis finrank)
open scoped Classical

namespace BoundsArithmetic

section Abstract

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {g : Place ℚ → V → ℝ} {E : Place ℚ → ℝ}

lemma low_basis [MinkowskiLaws.{0,0}] (hg : Good g) (he : Rounds g E) :
    ∃ b : Basis (Fin (finrank ℚ V)) ℚ V, ∑ i, height g (b i) ≤
      cost g + finrank ℚ V * loss (finrank ℚ V) E := by
  obtain ⟨b,-,hb⟩ := (MinkowskiLaws.discrete hg).exists_basis rfl
  refine ⟨b,?_⟩
  simp_rw [hb]
  rw [Fin.sum_univ_eq_sum_range, add_comm, ← sub_le_iff_le_add]
  exact (MinkowskiLaws.sum_minHeight hg he).2

omit [FiniteDimensional ℚ V] in
lemma spanning_cost (hg : Good g) (h0 : ∀ x, 0 ≤ height g x)
    {I : Type} [Fintype I] (v : I → V) (hv : Submodule.span ℚ (Set.range v) = ⊤) :
    cost g ≤ ∑ i, height g (v i) := by
  obtain ⟨s,hs⟩ := exists_linearIndependent' ℚ v
  obtain ⟨a,ha,hs,hli⟩ := hs
  let := Fintype.ofInjective a ha
  refine (hg.cost_le_sum_height (Basis.mk hli (hs.trans hv).ge)).trans ?_
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image a)) (fun i _ _ => h0 (v i))
  simpa [Finset.sum_image ha.injOn] using h

/-- Template with all costs bounded by a common parameter h (per dimension). -/
lemma select_many [MinkowskiLaws.{0,0}] (hg : Good g) (he : Rounds g E)
    {D ρ h H : ℝ} (hh : 0 ≤ h) (hH : 0 < H) (hH' : 3*h ≤ H * (ρ/2))
    (hr : (1-ρ/2)*D ≤ finrank ℚ V) (hr' : (finrank ℚ V : ℝ) ≤ D)
    (hl : loss (finrank ℚ V) E ≤ h)
    (hc : cost g ≤ D*h) (ht : ∀ x, -h ≤ height g x) :
    ∃ (s : ℕ) (u : Fin s → V), (1-ρ)*D ≤ s ∧ LinearIndependent ℚ u ∧
      ∀ i, u i ∈ ball g H := by
  obtain ⟨b,hb⟩ := low_basis hg he
  let t i := height g (b i) + h
  have ht0 i : 0 ≤ t i := neg_le_iff_add_nonneg.mp (ht _)
  have hD : 0 ≤ D := le_trans (by positivity) hr'
  let s := Finset.univ.filter (fun i => t i ≤ H)
  have hsmall : H * (sᶜ.card:ℝ) ≤ H * ((ρ/2)*D) := by
    calc
      _ ≤ ∑ i ∈ sᶜ, t i := by
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i hi => by
          simp [s] at hi; exact hi.le
      _ ≤ ∑ i, t i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun i _ _ => ht0 i
      _ ≤ 3*h*D := by
        simp only [t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        linarith only [hb, hc, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (finrank ℚ V)),
          mul_le_mul_of_nonneg_right hr' hh]
      _ ≤ _ := by rw [← mul_assoc H]; exact mul_le_mul_of_nonneg_right hH' hD
  choose a ha ha' using fun i => MinkowskiLaws.represent hg he (b i)
  let c := b.unitsSMul (fun i => Units.mk0 _ (ha i))
  let e := s.equivFin.symm
  refine ⟨s.card, _, ?_, c.linearIndependent.comp (Subtype.val ∘ e)
    (Subtype.val_injective.comp e.injective), ?_⟩
  · have : (s.card:ℝ) + sᶜ.card = finrank ℚ V := by exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin _)
    linarith only [hr, this, le_of_mul_le_mul_left hsmall hH]
  · intro i v
    unfold c
    rw [Function.comp_apply, Basis.unitsSMul_apply]
    refine (ha' (e i) v).trans (exp_le_exp.mpr (arch_mono _ ?_))
    refine le_trans ?_ (Finset.mem_filter.mp (e i).property).2
    unfold loss at hl
    dsimp [t]
    linarith only [hl, log_nonneg (show (1:ℝ) ≤ finrank ℚ V + 1 by simp)]

end Abstract

attribute [local instance] finite_W

section Shift
variable {L : Line ℚ} {A : Cover L} {n r : ℕ}

private def shift (hr : r ≤ n) (i : Fin (n-r+1)) :
    A.W r →ₗ[ℚ] A.W n :=
  A.Wshift 0 i.val (by omega)

private lemma shift_val (hr : r ≤ n) (i : Fin (n-r+1)) (x : A.W r) :
    (shift hr i x : A) = A.t ^ i.val * x := by
  simp [shift]

private lemma shift_span (hr : r ≤ n) (hd : L.d.natDegree ≤ r)
    {I : Type} [Fintype I] (b : Basis I ℚ (A.W r)) :
    Submodule.span ℚ (Set.range (fun i : Fin (n-r+1) × I => shift hr i.1 (b i.2))) = ⊤ := by
  rw [eq_top_iff, ← (A.frame.WBasis _).span_eq, Submodule.span_le]
  rintro _ ⟨⟨j,k⟩,rfl⟩
  have := A.frame.wt_le j
  let l : Fin (n-r+1) := ⟨min k.val (n-r), by omega⟩
  have hl : l.val = min k.val (n-r) := rfl
  let x := A.frame.WBasis (r:ℤ) ⟨j,⟨k.val-l.val, by omega⟩⟩
  have e : A.frame.WBasis (n:ℤ) ⟨j,k⟩ = shift hr l x := by
    refine Subtype.ext ?_
    simp only [Frame.WBasis_apply, shift_val, x, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (show l.val ≤ k.val by omega)]
  rw [e, ← b.sum_repr x, map_sum, SetLike.mem_coe]
  exact Submodule.sum_mem _ (fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l,i),rfl⟩))

lemma cost_shift [SpectralKit] (hr : r ≤ n) (hd : L.d.natDegree ≤ r)
    {I : Type} [Fintype I] (b : Basis I ℚ (A.W r)) :
    cost (g A n) ≤ ((n:ℝ)+1) * ∑ i, height (g A r) (b i) := by
  refine (spanning_cost (good_g A.frame n) (height_g_nonneg A.frame) _
    (shift_span hr hd b)).trans ?_
  calc
    _ ≤ ∑ i : Fin (n-r+1) × I, height (g A r) (b i.2) := by
      refine Finset.sum_le_sum fun i _ =>
        ((good_g A.frame n).hasMean_height _).le ((good_g A.frame r).hasMean_height _) ?_
      intro v
      have hne : shift hr i.1 (b i.2) ≠ 0 := (map_ne_zero_iff _ (show
        Function.Injective (shift hr i.1) from A.Wshift_injective ..)).mpr (b.ne_zero _)
      refine log_le_log (g_pos hne) ?_
      rw [g,shift_val]
      exact spectral_t_pow_mul_le _ (b i.2).prop.1 _
    _ ≤ _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n-r+1 ≤ n+1 by omega))
        (Finset.sum_nonneg (fun _ _ => height_g_nonneg A.frame _))

end Shift

theorem cost_long [MinkowskiLaws.{0,0}] [SpectralKit] [WindowKit] [DetCost]
    (B : Base) {bad : Set ℕ} (hb : bad.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Cover B.line, A.Regular → GoodOutside bad A →
      ∀ n : ℕ, twist B.line ≤ n →
      cost (g A n) ≤ ((n:ℝ)+1) * (C * A.deg * shape A.deg) := by
  let r := twist B.line
  obtain ⟨C,hC,hc⟩ := short_cost B hb
  let U := fieldLoss ℚ + mean (allow bad 0)
  have hu : 0 ≤ U := add_nonneg ((by norm_num : (0:ℝ) ≤ 100).trans (fieldLoss_ge _))
    (mean_nonneg (allow_light hb 0) (allow_nonneg _ _))
  have := dimFee_nn r
  refine ⟨C + ((r:ℝ)+1)*(U+4*dimFee r), by positivity, fun A hr hg n hn => ?_⟩
  obtain ⟨b,hb⟩ := low_basis (good_g A.frame r) (rounds_g A.frame hg hb r 0)
  refine (cost_shift hn (Nat.le_succ _) b).trans (mul_le_mul_of_nonneg_left
    (hb.trans ?_) (by positivity))
  have hs := shape_nonneg A.deg
  calc
    _ ≤ C * A.deg * shape A.deg +
        ((r:ℝ)+1)*A.deg * (U * shape A.deg + 4*(dimFee r * shape A.deg)) := by
      refine add_le_add (hc A hr hg) ?_
      refine mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_right hu (one_le_shape _))
        (mul_le_mul_of_nonneg_left (dimFee_bound A r) (by norm_num))) (by positivity)
        |>.trans (mul_le_mul_of_nonneg_right (dimension A r) (by positivity))
    _ = _ := by ring

/-! ## Change of model -/

lemma g_eq {p : ℕ} [Fact p.Prime] (v : PPlace ℚ p) {L : Line ℚ} (A : Cover L) (n : ℕ) :
    g A n v.place = refNorm p A n := by
  funext x
  rcases v with ⟨v,h⟩
  change v.resPrime.val = p at h
  subst p
  rfl

def delta (v : Place ℚ) (c : ℝ) (w : Place ℚ) := if w = v then c else 0

lemma mean_delta (v : Place ℚ) (c : ℝ) : HasMean (delta v c) c where
  light := (Set.finite_singleton v).subset (fun w hw => by_contra fun h => hw (ite_eq_right h))
  eq := by
    rw [mean_place, finsum_eq_single _ v]
    · simp [delta]
    · intro w hw; simp [delta,hw]

lemma rounds_copies {J V : Type} [Finite J] {g : Place ℚ → V → ℝ} {E : Place ℚ → ℝ}
    (he : Rounds g E) :
    Rounds (fun w => copies (ι := J) (g w)) E where
  light := he.light
  nonneg := he.nonneg
  up w hw x := by
    cases isEmpty_or_nonempty J
    · exact ⟨0, by simp [copies]⟩
    · obtain ⟨j,hj⟩ := Finite.exists_max (fun j => g w (x j))
      rw [show copies (g w) x = g w (x j) from
        le_antisymm (ciSup_le hj) (le_copies ..)]
      exact he.up w hw _

variable {B : Base} {A : Cover B.line} {p : ℕ} [Fact p.Prime]
variable {J : Type} [Fintype J] {n : ℕ}
variable {h : (J → A.W n) → ℝ} {v : PPlace ℚ p} {defect : ℝ}

/-- Packet gauge with one place changed. -/
def patch (v : PPlace ℚ p) (h : (J → A.W n) → ℝ) (w : Place ℚ) :=
  if w = v.place then h else copies (g A n w)

lemma good_patch [SpectralKit] (hh : Changed v defect h) : Good (patch v h) := by
  refine good_of_eventuallyEq ?_ (good_g A.frame n).copies ?_
  · intro w
    by_cases e : w = v.place
    · subst w; rw [patch,ite_eq_left rfl]; exact hh.gauge
    · rw [patch,ite_eq_right e]; exact ((good_g A.frame n).isGauge w).copies
  · exact (eventually_cofinite_ne v.place).mono fun _ e => ite_eq_right e

lemma rounds_patch [SpectralKit] (hh : Changed v defect h)
    {bad : Set ℕ} (hb : bad.Finite) (hp : p ∈ bad) (hg : GoodOutside bad A) :
    Rounds (patch v h) (allow bad 0) where
  light := allow_light hb 0
  nonneg := allow_nonneg bad 0
  up w hw x := by
    by_cases e : w = v.place
    · have he : Exceptional bad w := by
        subst w
        exact Or.inr ⟨_,show v.val.resPrime.val ∈ bad from by rwa [v.property],rfl⟩
      obtain ⟨q,hq,hq'⟩ := round_up w ((good_patch hh).nonneg w x)
      rw [mul_comm] at hq'
      exact ⟨q,hq,hq'.trans (mul_le_mul_of_nonneg_right
        ((le_exp_log _).trans (exp_le_exp.mpr (gap_le_allow he 0)))
        ((good_patch hh).nonneg _ _))⟩
    · rw [patch,ite_eq_right e]
      exact (rounds_copies (rounds_g A.frame hg hb n 0)).up w hw x

lemma height_patch [SpectralKit] (hh : Changed v defect h) (x) :
    -|defect| ≤ height (patch v h) x := by
  by_cases hx : x = 0
  · rw [hx, (good_patch hh).height_zero]
    exact neg_nonpos.mpr (abs_nonneg _)
  obtain ⟨j,hj,hj'⟩ := hh.lead x hx
  have hd := mean_delta v.place |defect|
  refine neg_le_iff_add_nonneg.mpr ((height_g_nonneg A.frame (x j)).trans ?_)
  rw [← hd.eq]
  refine (good_g A.frame n).height_le_add (good_patch hh) hd.light hj (fun w => ?_)
  by_cases e : w = v.place
  · subst w
    rw [g_eq, patch, ite_eq_left rfl, delta, ite_eq_left rfl]
    exact hj'.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by linarith [add_one_le_exp |defect|])) (hh.gauge.nonneg _))
  · rw [patch,ite_eq_right e,delta,ite_eq_right e,exp_zero,one_mul]
    exact le_copies ..

lemma cost_patch [SpectralKit] (hh : Changed v defect h) :
    cost (patch v h) ≤ (Fintype.card J : ℝ) *
      (cost (g A n) + |defect| *((n:ℝ)+1)*A.deg) := by
  cases isEmpty_or_nonempty J
  · rw [cost_subsingleton]
    simp
  let b := Module.finBasis ℚ (J → A.W n)
  have hc := (good_g A.frame n).cost_copies (κ:=J)
  let d := defect*((n:ℝ)+1)*A.deg
  have hc' := ((good_patch hh).hasMean_logDet b).le
    (((good_g A.frame n).copies.hasMean_logDet b).add (mean_delta v.place d))
    (fun w => by
      by_cases e : w = v.place
      · subst w
        rw [patch,ite_eq_left rfl,g_eq,delta,ite_eq_left rfl]
        exact hh.det b
      · rw [patch,ite_eq_right e,delta,ite_eq_right e,add_zero])
  rw [mul_add]
  refine hc'.trans (add_le_add hc.1 (le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast Fintype.card_pos (α:=J)))))
  unfold d
  gcongr
  exact le_abs_self _

/-! Conversion to the output section format. -/

def forget : (J → A.W n) →ₗ[ℚ] (J → A) :=
  LinearMap.pi (fun i => (A.W n).subtype ∘ₗ LinearMap.proj i)

omit [Fact p.Prime] in
lemma of_many {ρ H : ℝ}
    (hm : ∃ (s : ℕ) (u : Fin s → J → A.W n),
      (1-ρ) * (((n:ℝ)+1)*A.deg*Fintype.card J) ≤ s ∧
      LinearIndependent ℚ u ∧ ∀ i, u i ∈ ball (patch v h) H) :
    Many J ρ H (n+1) (Adapted p h) := by
  obtain ⟨s,u,hs,hu,hb⟩ := hm
  refine ⟨s,forget ∘ u, by simpa [mul_assoc] using hs, hu.map' _ (?_), ?_, ?_, ?_⟩
  · exact LinearMap.ker_eq_bot.mpr (fun _ _ h => funext fun j => Subtype.ext (congrFun h j))
  · intro i
    refine ⟨⟨u i,rfl,?_⟩,?_⟩
    · have := hb i v.place
      rwa [patch,ite_eq_left rfl, arch_eq_zero v.not_isInf, exp_zero] at this
    · intro q _ hq j
      let w : PPlace ℚ q := Classical.arbitrary _
      have ne : w.place ≠ v.place := by
        intro e
        have := Option.some.inj (congrArg Place.base e)
        exact hq (w.property.symm.trans ((congrArg Subtype.val this).trans v.property))
      have := hb i w.place
      rw [patch,ite_eq_right ne,g_eq,arch_eq_zero w.not_isInf,exp_zero] at this
      exact (le_copies _ (u i) j).trans this
  · intro i j
    rw [show ((n+1:ℕ):ℤ)-1 = n by simp]
    exact (u i j).property
  · intro i j t ht
    let w : Place ℚ := .inf (Classical.arbitrary _)
    have hw : w.IsInf := rfl
    have hne : w ≠ v.place := fun e => v.not_isInf (e ▸ hw)
    have := hb i w
    rw [patch,ite_eq_right hne,arch_eq hw] at this
    exact le_trans (le_spectral (u i j).prop.1 t ht)
      ((le_copies (g A n w) (u i) j).trans this)

/-! ## Simple estimates -/

lemma growth_shape {d m : ℕ} {growth : ℝ} (hd : d ≤ exp (growth*m)) (hn : m ≤ n+1) :
    shape d ≤ (|growth| + 4) * ((n:ℝ)+1) := by
  have hn' : (m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hn
  let a := |growth| * ((n:ℝ)+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hd' : (d:ℝ) ≤ exp a := hd.trans (exp_le_exp.mpr
    (mul_le_mul (le_abs_self _) hn' (by positivity) (by positivity)))
  have hl : log (d+d+2) ≤ log (4 * exp a) :=
    log_le_log (by positivity) (by linarith [one_le_exp ha])
  rw [log_mul (by norm_num) (by positivity),log_exp] at hl
  unfold shape
  rw [add_mul]
  change _ ≤ a + _
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

def maxDim (A : Cover B.line) (n : ℕ) (J : Type) [Fintype J] :=
  ((n:ℝ)+1)*A.deg*Fintype.card J

lemma pRank :
    (finrank ℚ (J → A.W n):ℝ) = finrank ℚ (A.W n) * (Fintype.card J : ℝ) := by
  simp [Module.finrank_pi_fintype, mul_comm]

lemma pRank_upper : (finrank ℚ (J → A.W n):ℝ) ≤ maxDim A n J := by
  rw [pRank]
  exact mul_le_mul_of_nonneg_right (dimension ..) (by positivity)

lemma pRank_lower {s : ℝ} (hs : (B.line.d.natDegree:ℝ) ≤ s * ((n:ℝ)+1)) :
    (1-s)*maxDim A n J ≤ finrank ℚ (J → A.W n) := by
  rw [maxDim, pRank, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [A.frame.finrank_W _,Nat.cast_sum,← mul_assoc,mul_comm _ (A.deg:ℝ)]
  have e (c : ℝ) : (A.deg:ℝ)*c = ∑ _i : Fin A.deg, c := by simp
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (show (1-s)*((n:ℝ)+1) ≤ n - B.line.d.natDegree + (1:ℝ) by linarith) ?_
  have := A.frame.wt_le i
  exact_mod_cast (show (n:ℤ) - B.line.d.natDegree + 1 ≤
    ((n:ℤ)-A.frame.wt i+1).toNat by omega)

lemma pRank_fee {G : ℝ} (hg : shape A.deg ≤ G * ((n:ℝ)+1)) {E : Place ℚ → ℝ}
    (hfix : fieldLoss ℚ + mean E + 4*log (Fintype.card J + 1) ≤ (n:ℝ)+1) :
    loss (finrank ℚ (J → A.W n)) E ≤ (5 + 4*G) * ((n:ℝ)+1) := by
  let j := Fintype.card J
  have hl : log (finrank ℚ (J → A.W n) + 1) ≤
      log (((n:ℝ)+1)*(A.deg+1)*(j+1)) := by
    apply log_le_log (by positivity)
    refine (add_le_add pRank_upper le_rfl).trans ?_
    unfold maxDim
    change ((n:ℝ)+1)*A.deg*j + 1 ≤ _
    rw [← sub_nonneg]
    ring_nf
    positivity
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hl
  unfold loss
  dsimp [j] at hl
  linarith only [hl, hg, plus_le_shape A.deg, hfix,
    log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)]

/-! ## Assembly -/

lemma patch_budget [SpectralKit] (hh : Changed v defect h)
    {K C G : ℝ} (hk : C*G + 1 ≤ K) (hC : 0 ≤ C)
    (hg : shape A.deg ≤ G*((n:ℝ)+1)) (hd : |defect| ≤ (n:ℝ)+1)
    (hc : cost (g A n) ≤ ((n:ℝ)+1) * (C * A.deg * shape A.deg)) :
    cost (patch v h) ≤ maxDim A n J * (K*((n:ℝ)+1)) := by
  refine (cost_patch hh).trans ?_
  unfold maxDim
  calc
    _ ≤ Fintype.card J * (((n:ℝ)+1) * (C*A.deg*(G*((n:ℝ)+1))) +
        ((n:ℝ)+1)*((n:ℝ)+1)*A.deg) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · refine hc.trans ?_; gcongr
      · gcongr
    _ = ((n:ℝ)+1)*A.deg*Fintype.card J * ((C*G+1)*((n:ℝ)+1)) := by ring
    _ ≤ _ := by gcongr

end BoundsArithmetic

open BoundsArithmetic

theorem Standard.assemblyStep [SpectralKit] [WindowKit] [DetCost]
    [MinkowskiLaws.{0,0}] : Standard where
  gauge v _ A n := by
    rw [← g_eq v]
    exact (good_g A.frame n).isGauge _
  spec B bad hb growth ρ hρ := by
    obtain ⟨C,hC,hc⟩ := cost_long B hb
    let G := |growth| + 4
    have hG : 0 ≤ G := by unfold G; positivity
    let K := max (C*G + 1) (5 + 4*G)
    have hk : C*G + 1 ≤ K := le_max_left ..
    have hk' : 1 ≤ K := le_trans (le_add_of_nonneg_left (by positivity)) hk
    let H := max 1 (3*K / (ρ/2))
    have hH : 1 ≤ H := le_max_left ..
    have hHK : 3*K ≤ H*(ρ/2) := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
    refine ⟨H,hH,fun p _ J _ defect => ?_⟩
    let bad' := insert p bad
    let E := allow bad' 0
    have fee := tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [
      eventually_ge_atTop (twist B.line + 1),
      fee.eventually (eventually_ge_atTop (fieldLoss ℚ + mean E +
        4*log (Fintype.card J + 1))),
      fee.eventually (eventually_ge_atTop |defect|),
      fee.eventually (eventually_ge_atTop (B.line.d.natDegree / (ρ/2)))
    ] with m hm hf hd hr
    intro A hreg hg hdeg n hn h v hh
    have := A.finite_W n
    have hn' : (m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hn
    have hw : shape A.deg ≤ G*((n:ℝ)+1) := growth_shape hdeg hn
    have hg' : GoodOutside bad' A :=
      fun q hq => hg q (fun h => hq (Set.mem_insert_of_mem _ h))
    have he : Rounds (patch v h) E :=
      rounds_patch hh (hb.insert _) (Set.mem_insert ..) hg'
    have hd' : |defect| ≤ (n:ℝ)+1 := le_trans hd hn'
    refine of_many (v:=v) (select_many (good_patch hh) he (D:=maxDim A n J)
      (h:=K*((n:ℝ)+1)) (by positivity) (by positivity) ?_ ?_ pRank_upper ?_ ?_ ?_)
    · rw [← mul_assoc, mul_right_comm H]
      exact mul_le_mul_of_nonneg_right hHK (by positivity)
    · exact pRank_lower ((div_le_iff₀' (by positivity)).mp (le_trans hr hn'))
    · exact (pRank_fee hw (le_trans hf hn')).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    · exact patch_budget hh hk hC hw hd' (hc A hreg hg n (by omega))
    · intro x
      exact le_trans (neg_le_neg (hd'.trans (le_mul_of_one_le_left (by positivity) hk')))
        (height_patch hh x)

end OAI.NumberTheory.Transcendence.Curves.RCost
