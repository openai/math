module

public import OAI.NumberTheory.Langlands.HasBound
import OAI.NumberTheory.Langlands.MeanLimit
import Mathlib.Tactic.Linarith

/-!
# Polarize and select a median

An abstract replica argument for rank lattices. Values have a bounded real rank.
Two values x and y on disjoint positions have a directed gap D x y, and can
be compared there to produce new values `lo x y` and `hi x y`. Ranks and gaps satisfy
some identities and inequalities from subobject lattices, but we do not axiomatize
positions, embeddings or symmetry. In particular we do **not** impose a zero diagonal
condition on D.

Given a value a, we produce a "replica Cauchy" sequence via a median/polarization
argument. At the same time we control **all** submodular, nonnegative,
directionally Lipschitz costs with a universal multiplicative loss.
-/

noncomputable section

namespace OAI.Probability.Langlands

open NumberTheory.Langlands

open Set Filter Topology

/-- Input data. -/
public structure ReplicaPolar (X : Type*) where
  rank : X → ℝ
  D : X → X → ℝ
  lo : X → X → X
  hi : X → X → X
  bounded : HasBound rank
  nonneg : ∀ x y, 0 ≤ D x y
  tri : ∀ x y z, D x z ≤ D x y + D y z
  balance : ∀ x y, rank x - rank y = D x y - D y x
  lo_eq : ∀ x y, rank (lo x y) = rank x - D x y
  hi_eq : ∀ x y, rank (hi x y) = rank y + D x y

namespace ReplicaPolar

variable {X Y : Type*} (R : ReplicaPolar X)

public structure SubmodCost (f : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  submod : ∀ x y, f (R.lo x y) + f (R.hi x y) ≤ f x + f y

@[expose] public def Rising (f : X → ℝ) : Prop :=
  ∀ x y, f x ≤ f y + R.D x y

@[expose] public def Falling (f : X → ℝ) : Prop :=
  ∀ x y, f x ≤ f y + R.D y x

private theorem bdd_D (x y : Y → X) : HasBound (fun i => R.D (x i) (y i)) :=
  ((R.bounded.comp x).sub (R.bounded.comp (fun i => R.lo (x i) (y i)))).congr (by
    intro i
    rw [R.lo_eq, sub_sub_cancel])

private theorem bdd_cost (a : X) {f : X → ℝ} (hf : R.SubmodCost f)
    (h : R.Rising f ∨ R.Falling f) : HasBound f := by
  rcases h with h|h
  · exact (HasBound.const 0).mono ((HasBound.const (f a)).add (R.bdd_D _ _))
      hf.nonneg (fun x => h x a)
  · exact (HasBound.const 0).mono ((HasBound.const (f a)).add (R.bdd_D _ _))
      hf.nonneg (fun x => h x a)

-- Feasible if our mean budgets all submodular costs.
private def Feasible (a : X) (μ : Mean X) : Prop :=
  ∀ (f : X → ℝ), R.SubmodCost f → HasBound f → μ f ≤ f a

private def two (μ : Mean X) : Mean (X × X) := μ.bind (fun x => μ.map (x, ·))

private def prodGap (q : X × X) := R.D q.1 q.2 * R.D q.2 q.1

private theorem bdd_prodGap : HasBound R.prodGap := (R.bdd_D ..).mul (R.bdd_D ..)

private theorem prodGap_nonneg (q : X × X) : 0 ≤ R.prodGap q :=
  mul_nonneg (R.nonneg ..) (R.nonneg ..)

private theorem prodGap_swap (x y : X) : R.prodGap (x,y) = R.prodGap (y,x) :=
  mul_comm _ _

/-- Linearize pairwise comparison into one-sided costs on the upper rank tail. -/
private theorem D_bound (x y : X) {ε : ℝ} (hε : 0 < ε)
    (h : R.rank x ≤ R.rank y + 2*ε) :
    R.D x y ≤ 3*ε + R.prodGap (x,y) / ε := by
  rcases le_total ε (R.D y x) with ha|ha
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (le_div_iff₀ hε).mpr (mul_le_mul_of_nonneg_left ha (R.nonneg x y))
  · refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (R.prodGap_nonneg _) hε.le))
    linarith only [h,ha,R.balance x y]

private theorem two_total (μ : Mean X) (f : X → ℝ) :
    two μ (fun q => f q.1 + f q.2) = μ f + μ f := by
  rw [Mean.add]
  simp [two]

private theorem balanced {μ : Mean X} {a : X} (hf : R.Feasible a μ)
    (hmax : ∀ ν, R.Feasible a ν → ν (fun x => (R.rank x)^2) ≤ μ (fun x => (R.rank x)^2)) :
    two μ R.prodGap = 0 := by
  -- random independent pair, return either lo or hi
  let lo (q : X × X) := R.lo q.1 q.2
  let hi (q : X × X) := R.hi q.1 q.2
  let ν := ((two μ).map lo).mix ((two μ).map hi)
    (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)
  have ev (f : X → ℝ) : ν f + ν f = two μ (fun q => f (lo q) + f (hi q)) := by
    unfold ν
    rw [Mean.mix_apply, Mean.map_apply, Mean.map_apply, Mean.add]
    ring
  have hfeas : R.Feasible a ν := by
    intro f hf' hb
    suffices ν f + ν f ≤ μ f + μ f by linarith only [this, hf f hf' hb]
    rw [ev, ← two_total]
    exact (two μ).mono ((hb.comp _).add (hb.comp _)) ((hb.comp _).add (hb.comp _))
      (fun q => hf'.submod ..)
  let f x := (R.rank x)^2
  have heq : ν f + ν f = μ f + μ f + 2 * two μ R.prodGap := by
    rw [ev, ← two_total, ← Mean.const_mul, ← Mean.add]
    apply Mean.congr
    rintro ⟨x,y⟩
    simp only [lo, hi, f, prodGap, R.lo_eq, R.hi_eq]
    rw [show R.rank x = R.D x y - R.D y x + R.rank y from sub_eq_iff_eq_add.mp (R.balance x y)]
    ring
  refine le_antisymm ?_ ((two μ).nonneg R.bdd_prodGap R.prodGap_nonneg)
  linarith only [heq, show ν f ≤ μ f from hmax ν hfeas]

private def loss (μ : Mean X) (x : X) := μ (fun y => R.prodGap (x,y))

private theorem loss_nonneg (μ : Mean X) (x : X) : 0 ≤ R.loss μ x :=
  μ.nonneg (R.bdd_prodGap.comp _) (fun _ => R.prodGap_nonneg _)

private theorem bdd_loss (μ : Mean X) : HasBound (R.loss μ) :=
  R.bdd_prodGap.mean (fun x => μ.map (x, ·))

private theorem exists_opt (a : X) : ∃ μ, R.Feasible a μ ∧ two μ R.prodGap = 0 := by
  let f := fun x => R.rank x ^ 2
  let S := {r : ℝ | ∃ μ, R.Feasible a μ ∧ μ f = r}
  have : Nonempty S := ⟨⟨_, Mean.dirac a, fun _ _ _ => le_rfl, rfl⟩⟩
  let l := Ultrafilter.of (atTop : Filter S)
  choose m hm hm' using fun r : S => r.prop
  have h : R.Feasible a (Mean.lim l m) := by
    intro g hg hb
    exact le_of_tendsto (Mean.tendsto_lim l m hb) (Eventually.of_forall fun r => hm r g hg hb)
  refine ⟨_, h, R.balanced h ?_⟩
  intro ν hν
  apply ge_of_tendsto (Mean.tendsto_lim l m (R.bounded.pow 2))
  filter_upwards [((eventually_ge_atTop (⟨_,ν,hν,rfl⟩ : S)).filter_mono (Ultrafilter.of_le _))]
    with r hr
  exact le_trans (show ν f ≤ r.1 from hr) (hm' r).ge

-- Pay a uniform lower bound on a set.
private theorem charge (μ : Mean X) (s : Set X) (c : ℝ) {f : X → ℝ}
    (hb : HasBound f) (hn : ∀ x, 0 ≤ f x) (h : ∀ x ∈ s, c ≤ f x) :
    c * μ.mass s ≤ μ f := by
  rw [← μ.indicator_const]
  exact μ.mono ((HasBound.const _).indicator s) hb (fun x => by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact h x hx
    · rw [indicator_of_notMem hx]
      exact hn x)

private theorem quantile (μ : Mean X) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ r : ℝ, ∀ ε > 0,
      0 < μ.mass {x | R.rank x ∈ Icc (r-ε) (r+ε)} ∧
      p ≤ μ.mass {x | R.rank x ≤ r+ε} ∧
      1-p ≤ μ.mass {x | r-ε ≤ R.rank x} := by
  let lt (r : ℝ) := {x | R.rank x < r}
  have hm : Monotone (fun r => μ.mass (lt r)) :=
    fun _ _ h => μ.mass_mono (fun _ hx => lt_of_lt_of_le hx h)
  let S := {r | μ.mass (lt r) < p}
  have hn : S.Nonempty := by
    obtain ⟨b,hb⟩ := R.bounded.lower
    have : lt b = ∅ := eq_empty_of_forall_notMem (fun x => not_lt.mpr (hb x))
    exact ⟨b, by change μ.mass (lt b) < p; rwa [this, Mean.mass_empty]⟩
  have hb : BddAbove S := by
    obtain ⟨b,hb⟩ := R.bounded.upper
    refine ⟨b, fun a ha => le_of_not_gt fun h => ?_⟩
    have : lt a = univ := eq_univ_of_forall (fun x => lt_of_le_of_lt (hb x) h)
    change μ.mass (lt a) < p at ha
    rw [this, Mean.mass_univ] at ha
    exact hp'.not_gt ha
  let r := sSup S
  refine ⟨r, fun ε hε => ?_⟩
  have h₁ : μ.mass (lt (r-ε)) < p := by
    obtain ⟨a,ha,h⟩ := exists_lt_of_lt_csSup hn (sub_lt_self r hε)
    exact (hm h.le).trans_lt ha
  have h₂ : p ≤ μ.mass {x | R.rank x ≤ r+ε} := by
    refine le_trans ?_ (μ.mass_mono (s := lt (r+ε)) (fun x hx => (show R.rank x < r+ε from hx).le))
    exact le_of_not_gt fun h => (lt_add_of_pos_right r hε).not_ge
      (le_csSup hb (show r+ε ∈ S from h))
  refine ⟨?_,h₂,?_⟩
  · refine pos_of_lt_add_right (?_ : μ.mass (lt (r-ε)) < _)
    refine h₁.trans_le (h₂.trans ?_)
    refine le_trans (μ.mass_mono ?_) (μ.mass_union_le _ _)
    intro x hx
    exact (lt_or_ge (R.rank x) (r-ε)).imp id (fun h => ⟨h,hx⟩)
  · have : (lt (r-ε))ᶜ = {x | r-ε ≤ R.rank x} := by ext; simp [lt]
    rw [← this, μ.mass_compl]
    linarith only [h₁]

private theorem gap_estimate (μ : Mean X) {r ε : ℝ} (hε : 0 < ε)
    {x z : X} (hx : R.rank x ≤ r+ε) (hz : r-ε ≤ R.rank z) :
    (R.D x z - 6*ε) * μ.mass {y | R.rank y ∈ Icc (r-ε) (r+ε)} ≤
      (R.loss μ x + R.loss μ z) / ε := by
  rw [loss, loss, ← Mean.add, ← Mean.div_const]
  refine charge _ _ _
    (((R.bdd_prodGap.comp _).add (R.bdd_prodGap.comp _)).div_const ε)
    (fun y => div_nonneg (add_nonneg (R.prodGap_nonneg _) (R.prodGap_nonneg _)) hε.le)
    (fun y hy => ?_)
  rw [R.prodGap_swap z y, add_div]
  linarith only [R.tri x y z, R.D_bound x y hε (by linarith only [hx,hy.1]),
    R.D_bound y z hε (by linarith only [hz,hy.2])]

private theorem cost_estimate {a : X} {μ : Mean X} (hμ : R.Feasible a μ)
    {x : X} {ε : ℝ} (hε : 0 < ε)
    {f : X → ℝ} (hf : R.SubmodCost f) (hb : HasBound f) {s : Set X} {p : ℝ}
    (hs : p ≤ μ.mass s)
    (h : ∀ y ∈ s, f x ≤ f y + (3*ε + R.prodGap (x, y) / ε)) :
    p * f x ≤ f a + (3*ε + R.loss μ x / ε) := by
  refine le_trans (mul_le_mul_of_nonneg_right hs (hf.nonneg x)) ?_
  refine le_trans ?_ (add_le_add (hμ f hf hb) le_rfl)
  rw [mul_comm, loss, ← Mean.div_const, ← μ.const (3*ε), ← μ.add, ← μ.add]
  exact charge _ _ _
    (hb.add ((HasBound.const _).add ((R.bdd_prodGap.comp _).div_const _)))
    (fun y => add_nonneg (hf.nonneg y)
      (add_nonneg (by positivity) (div_nonneg (R.prodGap_nonneg _) hε.le))) h

/-- The abstract replica selection principle.

Choose a rank quantile `p` in (0,1). Find replica-Cauchy values `v n` controlling all
costs, paying only 1/p for falling costs and 1/(1-p) for rising costs. The Cauchy
guarantee includes the diagonal.

Proof: among positive means budgeting every submodular cost, maximize the mean
squared rank. At that optimum, crossing two independent positions under iterated
mean cannot improve the objective, forcing the mean gap-product to vanish. Select
values near the chosen quantile, making their individual mean gap-products small.
Two selected values are close by comparison through a third value sampled near that
quantile. Costs are controlled by comparison through the upper and lower tails.
-/
public theorem exists_median (a : X) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ v : ℕ → X, (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, R.D (v n) (v m) ≤ ε) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ f, R.SubmodCost f →
        (R.Rising f → (1-p) * f (v n) ≤ f a + ε) ∧
        (R.Falling f → p * f (v n) ≤ f a + ε) := by
  obtain ⟨μ,hμ,hgap⟩ := R.exists_opt a
  obtain ⟨r,hr⟩ := R.quantile μ hp hp'
  obtain ⟨b, _, bp, bt⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have pick (n) : ∃ x, R.rank x ∈ Icc (r-b n) (r+b n) ∧ R.loss μ x ≤ b n := by
    by_contra! h
    have : 0 < μ (R.loss μ) :=
      (mul_pos (bp _) (hr (b n) (bp n)).1).trans_le
        (charge _ _ _ (R.bdd_loss μ) (R.loss_nonneg μ) (fun x hx => (h x hx).le))
    exact this.ne' hgap
  choose v hv hl using pick
  have good (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, R.rank (v n) ∈ Icc (r-ε) (r+ε) ∧ R.loss μ (v n) ≤ δ := by
    filter_upwards [bt.eventually (gt_mem_nhds hε),bt.eventually (gt_mem_nhds hδ)]
      with n (he : b n < ε) (hd : b n < δ)
    exact ⟨⟨by linarith only [(hv n).1,he], by linarith only [(hv n).2,he]⟩,
      (hl n).trans hd.le⟩
  refine ⟨v,?_,?_⟩
  · intro ε hε
    let d := ε/8
    have hd : 0 < d := by unfold d; positivity
    let t := μ.mass {x | R.rank x ∈ Icc (r-d) (r+d)}
    have ht : 0 < t := (hr d hd).1
    obtain ⟨N,hN⟩ := eventually_atTop.mp (good d (d*t*d) hd (by positivity))
    refine ⟨N,fun n hn m hm => ?_⟩
    have : R.D (v n) (v m) - 6*d ≤ 2*d := by
      apply le_of_mul_le_mul_right _ ht
      refine (R.gap_estimate μ hd (hN n hn).1.2 (hN m hm).1.1).trans ((div_le_iff₀ hd).mpr ?_)
      exact (add_le_add (hN n hn).2 (hN m hm).2).trans (by rw [two_mul, add_mul, add_mul])
    unfold d at this
    linarith only [this]
  · intro ε hε
    let d := ε/4
    have hd : 0 < d := by unfold d; positivity
    filter_upwards [good d (d*d) hd (by positivity)] with n hn f hf
    have h₀ : 3*d + R.loss μ (v n) / d ≤ ε := by
      refine le_trans (add_le_add le_rfl ((div_le_iff₀ hd).mpr hn.2)) ?_
      unfold d
      linarith only
    constructor
    · intro hf'
      refine (R.cost_estimate hμ hd hf (R.bdd_cost a hf (Or.inl hf')) (hr d hd).2.2 ?_).trans
        (add_le_add le_rfl h₀)
      intro y (hy : r-d ≤ R.rank y)
      exact (hf' (v n) y).trans (add_le_add le_rfl
        (R.D_bound _ _ hd (by linarith only [hy,hn.1.2])))
    · intro hf'
      refine (R.cost_estimate hμ hd hf (R.bdd_cost a hf (Or.inr hf')) (hr d hd).2.1 ?_).trans
        (add_le_add le_rfl h₀)
      intro y (hy : R.rank y ≤ r+d)
      rw [R.prodGap_swap]
      exact (hf' (v n) y).trans (add_le_add le_rfl
        (R.D_bound _ _ hd (by linarith only [hy,hn.1.1])))

end ReplicaPolar
end OAI.Probability.Langlands
