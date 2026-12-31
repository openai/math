module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Visor
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reserve
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.ERealIntegral
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reserve transfer by adding scores in a misty frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open _root_.MeasureTheory Filter _root_.Topology

variable {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]

/-- Bounded Lovász superadditivity and usc. -/
structure Sunny (D : Degree N) : Prop where
  add {F G : Score N} (h : F.Bounded) (k : G.Bounded) :
    D.lovasz F + D.lovasz G ≤ D.lovasz (F + G)
  usc {a b c : ℝ} {F : Score N} {G : ℕ → Score N} (h : F.InRange a b)
    (k : ∀ n, (G n).InRange a b) (lim : Tendsto (fun n => (G n).d1 F) atTop (𝓝 0))
    (le : ∀ n, ↑c ≤ D.lovasz (G n)) : ↑c ≤ D.lovasz F

/-- Reserve for cut heights. -/
def Shade (D : Degree N) (c : ℝ) (F : Score N) : Prop :=
  Reserve (-D.total) c (fun t => -(D (F.ge t)))

variable {D : Degree N}

theorem shade_iff (np : ∀ x, D x ≤ 0) (F : Score N) (c : ℝ) :
    Shade D c F ↔ ∀ r, 0 ≤ r → ↑(-c) ≤ D.lovasz (F.clip (-r) r) := by
  unfold Shade Reserve
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  let μ := volume.restrict (Set.Ioc (-r) r)
  have zero (x) : (D x).toENNReal = 0 := EReal.toENNReal_of_nonpos (np x)
  have eq : eIntegral μ (fun t => -(D (F.ge t))) =
      -(eIntegral μ fun t => D (F.ge t)) := by
    simp only [eIntegral, neg_neg, zero]; simp
  rw [eq, EReal.neg_le, ← d_clip D F hr, ← EReal.coe_neg]
  rw [neg_add, mul_neg, neg_neg, add_comm, EReal.coe_add]
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right

private def cl (r x : ℝ) := max (min x r) (-r)

private theorem clipRealizes {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {F : Score N} {f : Ω → ℝ} {G : Grid Ω N} (r : ℝ) (h : G.Realizes F f) :
    G.Realizes (F.clip (-r) r) (fun x => cl r (f x)) :=
  (h.inf (G.realizes_constant _)).sup (G.realizes_constant _)

/-- Clipping a sum of truncated scores tends to clipping their sum.
No moment conditions needed. -/
private theorem clip_sum_tendsto (F G : Score N) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ((F.clip (-n) n + G.clip (-n) n).clip (-r) r).d1
      ((F + G).clip (-r) r)) atTop (𝓝 0) := by
  have x := F.realizes_fst G
  have y := F.realizes_snd G
  have a (n) := clipRealizes r ((clipRealizes n x).add (clipRealizes n y))
  have b := clipRealizes r (x.add y)
  simp_rw [fun n => (a n).d1 b]
  have cb (t) : |cl r t| ≤ r :=
    abs_le.mpr ⟨le_max_right .., max_le (min_le_right ..) (neg_le_self hr)⟩
  rw [← integral_zero (α := ℝ × ℝ) (G := ℝ) (μ := (F.pairGrid G).law)]
  refine tendsto_integral_of_dominated_convergence (fun _ => r+r) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (((a n).meas.sub b.meas).norm).aestronglyMeasurable
  · exact fun n => .of_forall fun p => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub ..).trans (add_le_add (cb _) (cb _))
  · exact .of_forall fun p => by
      refine tendsto_const_nhds.congr' ?_
      have ev (x : ℝ) : ∀ᶠ n : ℕ in atTop, cl n x = x := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
          with n hn
        rw [cl, min_eq_left (abs_le.mp hn).2, max_eq_left (abs_le.mp hn).1]
      filter_upwards [ev p.1, ev p.2] with n hx hy
      rw [hx, hy, sub_self, abs_zero]

variable {L M : Type*} [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M] [CutOK M]

/-- A marker score covered by a wound score up to a unit loss. -/
def Cast (P : IndepPair L M N) (b : L) (B : ℝ) (F : Score N) : Prop :=
  ∃ x : Score M, x.L2 ∧ x.pair x ≤ B ∧ ∀ t, P.rect b (x.ge (t + 1)) ≤ F.ge t

variable {P : IndepPair L M N} {b : L} {F G : Score N} {B t : ℝ}

open Set in
private theorem Cast.misty (m : rk (⊤ : M) = 1)
    (h : Cast P b B F) (ht : t ≤ 0) {n : ℝ} (hn : 0 ≤ n) :
    ∃ x : M, 1 - 10 * (1+B) * (1 + t^2)⁻¹ ≤ rk x ∧
      P.rect b x ≤ (F.clip (-n) n).ge (t/2) := by
  obtain ⟨X,hX,var,le⟩ := h
  refine ⟨_, ?_, (le (t/2)).trans ?_⟩
  · rw [sub_le_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    let U := Ici (t/2 + 1)
    calc
      _ = ∫ x, Uᶜ.indicator (fun _ => 1+t^2) x ∂X.law := by
        rw [integral_indicator measurableSet_Ici.compl, setIntegral_const, smul_eq_mul,
          measureReal_compl measurableSet_Ici, X.law_real_univ, X.law_real_Ici, m]
      _ ≤ ∫ x, 10 * (1 + x ^ 2) ∂X.law := by
        apply integral_mono ((integrable_const _).indicator measurableSet_Ici.compl)
          (((integrable_const _).add hX).const_mul _)
        intro x
        change Uᶜ.indicator _ _ ≤ 10 * (1 + x ^ 2)
        by_cases h : x ∈ Uᶜ
        · rw [indicator_of_mem h]
          have : -t ≤ 2 * (1-x) := by
            have : x < t/2 + 1 := lt_of_not_ge h
            linarith
          nlinarith [sq_nonneg (x+1)]
        rw [indicator_of_notMem h]
        positivity
      _ = 10 * (1 + X.pair X) := by
        rw [integral_const_mul, integral_add (integrable_const _) hX, integral_const,
          smul_eq_mul, X.law_real_univ, m, one_mul, Score.pair_self_eq_integral]
      _ ≤ _ := by gcongr
  · rw [Score.ge_clip, ite_eq_left (show t/2 ≤ n by linarith)]
    split; exacts [le_top, le_rfl]

private theorem cast_misty_add (m : rk (⊤ : M) = 1)
    (h : Cast P b B F) (k : Cast P b B G) (ht : t ≤ 0) {n : ℝ} (hn : 0 ≤ n) :
    ∃ x : M, 1 - 20 * (1+B) * (1 + t^2)⁻¹ ≤ rk x ∧
      P.rect b x ≤ (F.clip (-n) n + G.clip (-n) n).ge t := by
  obtain ⟨x,xx,xe⟩ := h.misty m ht hn
  obtain ⟨y,yy,ye⟩ := k.misty m ht hn
  refine ⟨x ⊓ y, ?_, ?_⟩
  · have : rk (x ⊔ y) ≤ 1 := (rk_mono le_top).trans_eq m
    linarith [rk_sup_add_rk_inf x y]
  rw [Score.ge_eq_iInf_gt]
  refine le_iInf₂ fun s hs => ?_
  rw [Score.gt_add]
  exact le_iSup₂_of_le (t/2,t/2) (by dsimp; linarith) (le_inf
    ((P.rect_mono le_rfl inf_le_left).trans xe)
    ((P.rect_mono le_rfl inf_le_right).trans ye))

/-- Reserve transfer by addition. Negative tails of both scores are controlled
on each label, allowing the sum of clips to pay for a clipped sum. -/
theorem shade_add {ι : Type*} [Finite ι] {b : ι → L} (cover : (⨆ i, b i) = ⊤)
    (m : rk (⊤ : M) = 1) (np : ∀ x, D x ≤ 0)
    (cyl : ∀ t, ∃ a, D.hn.ge t = P.left a)
    (sunny : Sunny D) (hB : 0 ≤ B)
    (h : ∀ i, Cast P (b i) B F) (k : ∀ i, Cast P (b i) B G)
    {c d : ℝ} (s : Shade D c F) (s' : Shade D d G) :
    Shade D (c + d + 20 * (1 + B) * Real.pi * -D.total) (F + G) := by
  rw [shade_iff np] at s s' ⊢
  intro r hr
  have neg := neg_le_self hr
  refine sunny.usc (Score.inRange_clip _ neg) (fun _ => Score.inRange_clip _ neg)
    (clip_sum_tendsto F G hr) ?_
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have adds := (add_le_add (s n hn) (s' n hn)).trans
    (sunny.add (F.bounded_clip ..) (G.bounded_clip ..))
  have bound := adds.trans (visor P cover m D np cyl
    (integrable_inv_one_add_sq.const_mul _) (by intro; positivity) _ (fun _ ht i =>
      cast_misty_add m (h i) (k i) ht hn) hr)
  rw [integral_const_mul, integral_univ_inv_one_add_sq, ← EReal.coe_add] at bound
  rw [← (EReal.addLECancellable_coe (20 * (1+B) * Real.pi * -D.total)).add_le_add_iff_right,
    ← EReal.coe_add, neg_add, neg_add, ← sub_eq_add_neg _ (20 * _ * _ * _), sub_add_cancel]
  exact bound

open Set in
private theorem marker_bound (m : rk (⊤ : M) = 1) {X : Score M} (x : X.L2)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t => rk (X.ge t)) (Ioc (-r) r) volume ∧
      (∫ t in Ioc (-r) r, rk (X.ge t)) ≤ r+1 + X.pair X := by
  let f (t : ℝ) := (Ici t).indicator (fun _ => (1 : ℝ))
  have i : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (-r) r)).prod X.law) := by
    have : Function.uncurry f = ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun _ => 1) := by
      ext p
      by_cases h : p.1 ≤ p.2 <;> simp [Function.uncurry, f, Set.indicator, h]
    rw [this]
    exact (integrable_const _).indicator (measurableSet_le measurable_fst measurable_snd)
  have eq (t : ℝ) : rk (X.ge t) = ∫ y, f t y ∂X.law := by
    simp [f, integral_indicator measurableSet_Ici]
  simp_rw [eq]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [integral_integral_swap i]
  calc
    _ ≤ ∫ y, r+1 + y^2 ∂X.law := by
      refine integral_mono i.integral_prod_right ((integrable_const _).add x) ?_
      intro y
      have g : (fun t => f t y) = (Iic y).indicator (fun _ => 1) := by
        ext t
        by_cases h : t ≤ y <;> simp [f, indicator, h]
      change (∫ t in Ioc (-r) r, f t y) ≤ r+1 + y^2
      rw [g, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
      exact max_le (by nlinarith [min_le_right r y]) (by positivity)
    _ = _ := by
      rw [integral_add (integrable_const _) x, integral_const, smul_eq_mul, X.law_real_univ, m,
        one_mul, Score.pair_self_eq_integral]

variable [CutOK L]

/-- Reserve transfer by adding a static marker. -/
theorem shade_static {ι : Type*} [Finite ι] {b : ι → L} (cover : (⨆ i, b i) = ⊤)
    (m : rk (⊤ : M) = 1) (np : ∀ x, D x ≤ 0)
    (cyl : ∀ t, ∃ a, D.hn.ge t = P.left a)
    (sunny : Sunny D)
    (h : ∀ i, Cast P (b i) B F)
    {c : ℝ} (s : Shade D c F) {X : Score M}
    (x : X.L2) (bd : X.pair X ≤ B)
    (d : ∀ t, ↑(rk (X.ge t) * D.total) ≤ D (P.right (X.ge t))) :
    Shade D (c + (1 + B) * (1 + 20 * Real.pi) * -D.total) (F + P.rightHom.mapScore X) := by
  have hB := X.pair_self_nonneg.trans bd
  have pos : 0 ≤ -D.total := neg_nonneg.mpr (EReal.coe_nonpos.mp (by simpa using np ⊤))
  rw [show c + _ = c + (1+B) * -D.total + 20 * (1+B) * Real.pi * -D.total by ring]
  refine shade_add cover m np cyl sunny hB h ?_ s ?_
  · intro i
    refine ⟨X,x,bd,fun t => ?_⟩
    exact inf_le_right.trans (P.rightHom.monotone (X.ge_antitone (by linarith)))
  intro r hr
  obtain ⟨j,jb⟩ := marker_bound m x hr
  have le (t) : -(D ((P.rightHom.mapScore X).ge t)) ≤ ↑(rk (X.ge t) * -D.total) := by
    rw [mul_neg, EReal.coe_neg, EReal.neg_le_neg_iff]
    exact d t
  refine (eIntegral_mono le).trans ?_
  rw [eIntegral_coe (Integrable.mul_const j _), integral_mul_const, EReal.coe_le_coe_iff,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right (jb.trans (by linarith)) pos

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
