module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook
public import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.NumberTheory.Langlands.LatticeModifications.Width

/-!
# An occupancy criterion via lengths of prefixes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}] {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]
variable (N : Notebook C X)

lemma rk_tau_bid (a : Picks X) (i e) (d) {w} (hw : 0 ≤ w) :
    rk ((tau w _).push (N.bid a i e d)) = rk (N.bid a i e (d - w)) := by
  have : (tau w _).push (N.bid a i e d) =
      (a i).sup (fun x => genTail d (d - w) (N.cut i e x)) :=
    eq_of_forall_ge_iff fun y => by
      simp only [bid, genTail, Mor.push_le_iff, Finset.sup_le_iff, sub_sub_cancel]
  rw [this, rk_sup_genTail_eq _ _ (sub_le_self d hw)]
  rfl

lemma stub_amount (g : Gauge U) {c} (hc : 1 ≤ c) (a i e) :
    rk (N.stub a g hc i e) / N.scale g i =
      N.amount g a c i e - N.amount g a (c-1) i e := by
  have hi := le_mul_of_one_le_right (g.pos i).le hc
  unfold amount stub
  rw [← sub_div, mul_sub, mul_one, ← N.rk_tau_bid _ _ _ _ (g.pos i).le]
  congr 1
  rw [eq_sub_iff_add_eq', Sb.rk_eq, Sb.rk_eq, Length.sb_pull,
    Mor.monic_iff_ker.mp (monic_up _ hi), Length.sb_bot, add_zero,
    (exact_up_tau _ hi).range, Length.sb_push_add]
  rfl

variable {N} in
lemma Covers.stub {t : Gauge U → Ticket X} {K}
    (cover : N.Covers t K) (g) {c} (hc : 1 ≤ c)
    (a) (ha : a ∈ N.arrays U (t (g.long hc))) {ε} (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e,
      gap (N.stub a g hc i e) (genRed _ (K i e)) / N.scale g i ≤ ε := by
  have cp := zero_lt_one.trans_le hc
  filter_upwards [cover _ _ ha _ (div_pos hε cp)] with i hi e
  have hbid := hi e
  rw [show N.scale (g.long hc) i = N.scale g i * c from mul_right_comm _ _ _,
    ← div_div, div_le_div_iff_of_pos_right cp] at hbid
  apply le_trans _ hbid
  refine div_le_div_of_nonneg_right ?_ (N.scale_pos g i).le
  rw [← genRed_up _ (le_mul_of_one_le_right (g.pos i).le hc)]
  exact Mor.gap_pull ..

lemma page_rk (K : N.Pages) (g : Gauge U) (i e) :
    rk (genRed (g.w i) (K i e)) / N.scale g i = rk (K i e) / N.unit i := by
  rw [rk_genRed, max_eq_left (g.pos i).le, scale, mul_div_mul_left _ _ (g.pos i).ne']

omit [GenericKit] in
lemma rdist_four {L : Type*} [Lattice L] [Ranked L] (x y : L) {d r ε : ℝ}
    (hgap : gap x y / d ≤ ε/4)
    (upper : rk y / d ≤ r + ε/4) (lower : r - ε/4 ≤ rk x / d) :
    rdist x y / d ≤ ε := by
  rw [rdist, gap, gap, inf_comm y, add_div]
  simp only [gap, sub_div] at *
  linarith

variable {N}

lemma occupied {t : Gauge U → Ticket X} {K r}
    (sz : N.Size U K r) (cover : N.Covers t K)
    (earn : ∀ g ε, 0 < ε → ∃ c, ∃ hc : 1 ≤ c,
      ∃ a ∈ N.arrays U (t (g.long hc)), ∀ᶠ i in U.f, ∀ e,
        r - ε ≤ N.amount g a c i e - N.amount g a (c-1) i e) :
    N.Occupied t K r where
  size := sz
  covers := cover
  attains g ε hε := by
    have hp : 0 < ε / 4 := by positivity
    obtain ⟨c,hc,a,ha,h⟩ := earn g _ hp
    refine ⟨c,hc,a,ha,?_⟩
    filter_upwards [h, cover.stub g hc a ha hp, sz _ hp] with i hi hg hs e
    refine rdist_four (r := r) _ _ (hg e) ?_ ?_
    · rw [N.page_rk]
      exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hs e))
    · exact N.stub_amount g hc a i e ▸ hi e

structure Profile (N : Notebook C X) (t : Gauge U → Ticket X) (F : ℝ → ℝ) : Prop where
  upper (g) (d) (hd : d ∈ Set.Ioc 0 1) (a) (ha : a ∈ N.arrays U (t g)) (ε) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e, N.amount g a d i e ≤ F d + ε
  sharp (g) (ε) : 0 < ε → ∃ a ∈ N.arrays U (t g),
    ∀ᶠ i in U.f, ∀ e, F 1 - ε ≤ N.amount g a 1 i e

omit [GenericKit] in
private lemma secant {F : ℝ → ℝ} {r ε : ℝ} (h : HasDerivAt F r 1) (hε : 0 < ε) :
    ∃ c, 1 < c ∧ r - ε < (F 1 - F ((c-1) / c)) * c := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE _)
  obtain ⟨x, hx, hx'⟩ := ((ht.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
    (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  have h₁ := sub_pos.mpr hx'.2
  refine ⟨1 / (1-x), (lt_div_iff₀ h₁).mpr (by linarith [hx'.1]), ?_⟩
  rw [show (1 / (1-x) - 1) / (1 / (1-x)) = x by field_simp; ring,
      mul_one_div, ← slope_def_field, slope_comm]
  exact hx

lemma amount_long (g : Gauge U) {c} (hc : 1 ≤ c) (a d i e) :
    N.amount (g.long hc) a d i e = N.amount g a (c * d) i e / c := by
  unfold amount
  rw [← mul_assoc, div_div,
      show N.scale (g.long hc) i = _ from mul_right_comm _ _ _]
  rfl

lemma Profile.occupied {t : Gauge U → Ticket X} {F K r}
    (h : N.Profile t F) (sz : N.Size U K r) (cover : N.Covers t K)
    (der : HasDerivAt F r 1) :
    N.Occupied t K r := by
  apply Notebook.occupied sz cover
  intro g ε pos
  obtain ⟨c, hc, hs⟩ := secant der (half_pos pos)
  have cp := zero_lt_one.trans hc
  have he : 0 < ε / 4 / c := by positivity
  obtain ⟨a,ha,hlo⟩ := h.sharp (g.long hc.le) _ he
  refine ⟨c,hc.le,a,ha,?_⟩
  have hx : (c-1) / c ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hc) cp, (div_le_iff₀ cp).mpr (by linarith)⟩
  filter_upwards [hlo, h.upper _ _ hx a ha _ he] with i lo up e
  specialize lo e
  specialize up e
  rw [amount_long, mul_one, le_div_iff₀ cp, sub_mul, div_mul_cancel₀ _ cp.ne'] at lo
  rw [amount_long, mul_div_cancel₀ _ cp.ne', div_le_iff₀ cp, add_mul,
    div_mul_cancel₀ _ cp.ne'] at up
  linarith only [lo,up,hs]

abbrev Tickets (U : UFrame I) (X : I → Type) := Gauge U → Ticket X

def Subticket (s t : Tickets U X) : Prop :=
  ∀ g n, ∀ᶠ i in U.f, ∀ x, ⟨i,x⟩ ∈ s g n → ⟨i,x⟩ ∈ t g n

lemma Subticket.arrays {s t : Tickets U X} (h : Subticket s t)
    {g} : N.arrays U (s g) ⊆ N.arrays U (t g) := by
  rintro a ⟨n,k,ha⟩
  refine ⟨n,k,?_⟩
  filter_upwards [ha,h g n] with i hi hs using ⟨fun x hx => hs x (hi.1 x hx),hi.2⟩

/-- Ticket `t` (e.g., moving plaques) squeezed between two profiled families
with approximately the same forecast; upper family also surrounding reference `s`. -/
structure Collar (N : Notebook C X) (s t : Tickets U X) (F : ℝ → ℝ) : Prop where
  inner (δ : ℝ) : 0 < δ →
    ∃ u G, N.Profile u G ∧ Subticket u t ∧ F 1 - δ < G 1
  outer (d δ : ℝ) : d ∈ Set.Ioc 0 1 → 0 < δ →
    ∃ u G, N.Profile u G ∧ Subticket s u ∧ Subticket t u ∧
      (∀ g, Monotone (u g)) ∧ G d < F d + δ

variable {s t : Tickets U X} {F : ℝ → ℝ} {K : N.Pages}

lemma Collar.profile (c : N.Collar s t F) : N.Profile t F where
  upper g d hd a ha ε pos := by
    obtain ⟨u,G,h,_,hu,_,hg⟩ := c.outer d _ hd (half_pos pos)
    filter_upwards [h.upper g d hd a (hu.arrays ha) _ (half_pos pos)] with i hi e
    linarith [hi e]
  sharp g ε pos := by
    obtain ⟨u,G,h,hu,hg⟩ := c.inner _ (half_pos pos)
    obtain ⟨a,ha,h⟩ := h.sharp g _ (half_pos pos)
    refine ⟨a,hu.arrays ha, ?_⟩
    filter_upwards [h] with i hi e
    linarith [hi e]

lemma union_gap [∀ i, DecidableEq (X i)] (g : Gauge U) (a b i e) :
    gap (N.bid a i e (g.w i)) (N.bid b i e (g.w i)) / N.scale g i =
      N.amount g (fun i => a i ∪ b i) 1 i e - N.amount g b 1 i e := by
  unfold amount
  rw [mul_one]
  simp only [gap_eq, bid, Finset.sup_union, sub_div]

lemma Collar.covers (c : N.Collar s t F) (h : N.Profile s F) (hk : N.Covers s K) :
    N.Covers t K := by
  classical
  intro g a ha ε pos
  have δ : 0 < ε/4 := by positivity
  have h1 : (1:ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨u,G,p,hs,ht,mon,hg⟩ := c.outer 1 _ h1 δ
  obtain ⟨b,hb,lo⟩ := h.sharp g _ δ
  have up := p.upper g _ h1 _ (rolls.union (mon g) N.mass_pos (ht.arrays ha) (hs.arrays hb)) _ δ
  filter_upwards [lo, up, hk _ b hb _ δ] with i hlo hup hb e
  refine le_trans (div_le_div_of_nonneg_right
    (gap_triangle _ (N.bid b i e _) _) (N.scale_pos g i).le) ?_
  rw [add_div, union_gap]
  linarith only [hlo e, hup e, hb e, hg]

end OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook
