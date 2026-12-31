module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourRow
public import OAI.NumberTheory.Langlands.Fr.Clasp
import OAI.NumberTheory.Langlands.Fr.RibbonMelt
import OAI.NumberTheory.Langlands.Fr.Clear
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cofinal
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Scale
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# The bracket condition

We find thick brackets by reducing a ribbon to shallow depth.
Each cell changes the shallow lattice by at most a level of p.
Moreover given one grid bound in advance, a wider grid fits the brackets
uniformly: no lower bound on shallow depth is needed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Real Matrix Period _root_.Topology Filter

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Q" => GL ι ℚ_[p.val]
local notation "G" => Fr p ι
local notation "pl" => rat (uniform p ι)

/-- Inclusion at some shallow positive depth. -/
def Shallow (x y : G) := ∃ d > 0, SubAt d x y

namespace Shallow

variable {x y z : Fr p.val ι}

lemma trans (h : Shallow x y) (k : Shallow y z) : Shallow x z := by
  obtain ⟨d, a, b⟩ := h
  obtain ⟨e, c, r⟩ := k
  exact ⟨min d e, lt_min a c, (b.mono (min_le_left ..)).trans (r.mono (min_le_right ..))⟩

lemma left (h : Shallow x y) (z : G) : Shallow (z * x) (z * y) := by
  obtain ⟨d, a, b⟩ := h
  exact ⟨d, a, b.left z⟩

lemma of_deck (h : deck x ≤ deck y) : Shallow x y :=
  ⟨1, zero_lt_one, subAt_of_deck_le h _⟩

lemma of_to {T : ℝ} {f g : ℝ → G} (hT : 0 < T) (h : SubTo T f g)
    {u} (hu : u ∈ slit p) : Shallow (f u) (g u) :=
  ⟨_, mul_pos hT (exp_pos _), h u hu⟩

lemma rat_iff (g b : Q) :
    Shallow (rat g) (rat b) ↔ lat g ≤ lat b := by
  refine ⟨?_, fun h => ⟨1, zero_lt_one, subAt_rat h⟩⟩
  rintro ⟨d, hd, h⟩
  rw [SubAt, ← map_inv, ← map_mul] at h
  let := degreeAPI p
  rw [lat_le_iff_whole]
  intro i j
  rw [Padic.norm_le_one_iff_val_nonneg, ← ord_padic, ← isInt_some]
  exact ⟨d, hd, h i j⟩

lemma uniform_shrink (n : ℕ) (x : G) : Shallow (pl ^ n * x) x := by
  have h := ((rat_iff ..).mpr (lat_uniform_pow (1:Q) n)).left x
  rw [((rat_uniform_commute x).pow_left n).eq]
  simpa using h

lemma cell (c : Cell p ι) (h : c.Fit) :
    Shallow (pl * c.frame) c.lower := by
  let := degreeAPI p
  have hz : 0 ≤ Fr.ord ((c.factor⁻¹).val * (p.val:FrameC p)) := by
    have e := ord_mul c.factor.isUnit ((c.factor⁻¹).isUnit.mul p_is_unit)
    rw [← mul_assoc, c.factor.mul_inv, one_mul, ord_p, h.ord] at e
    linarith only [e]
  obtain ⟨d, hd, hz⟩ := (isInt_some _).mpr hz
  refine ⟨d, hd, ?_⟩
  rw [(rat_uniform_commute c.frame).eq, SubAt, Cell.lower,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, Units.val_mul, rat_uniform_val]
  intro i j
  change IsInt d (((diagonal fun k => ((if k ∈ c.pick then c.factor else 1)⁻¹).val) * (p.val : Matrix ι ι (FrameC p))) i j)
  rw [diagonal_mul, Matrix.natCast_apply]
  by_cases e : i = j
  · rw [ite_eq_left e]
    split
    · exact hz
    · simp
  · simp [e]

lemma ribbon {α : Type} {c : α → Cell p ι} {r}
    (h : Ribbon.Fit r c) : ∀ n : ℕ, r.steps.length ≤ n →
      Shallow (pl ^ n * r.first) r.last := by
  refine h.induction (motive:=fun r => ∀ n, r.steps.length ≤ n →
    Shallow (pl ^ n * r.first) r.last) ?_ ?_
  · intro r _ e n _
    exact (uniform_shrink ..).trans (of_deck e.le)
  intro r s a list el ef en ca _ ih n hn
  rw [list, List.length_cons] at hn
  cases n with | zero => omega | succ n =>
    rw [el, pow_succ, mul_assoc]
    apply Shallow.trans _ (ih n (Nat.le_of_succ_le_succ hn))
    rw [en]
    exact (((of_deck ef.le).left pl).trans (cell _ ca)).left _

lemma bounds {M : ℝ → G} (h : StepOn M (slit p)) {g b : Q} (hl : lat b ≤ lat g)
    (hm : ∀ u ∈ slit p, Shallow (rat b) (M u) ∧ Shallow (M u) (rat g)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Bounds g b M t := by
  filter_upwards [eventually_subTo (StepOn.const _) h (fun u hu => (hm u hu).1),
    eventually_subTo h (StepOn.const _) (fun u hu => (hm u hu).2)] with t a d
  exact ⟨h, hl, a, d⟩

end Shallow

namespace Grid

open ArithmeticGeometry.Langlands

abbrev top (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) := (bot p ι n)⁻¹

lemma le (n : ℕ) : lat (bot p ι n) ≤ lat (top p ι n) := by
  simpa using (lat_uniform_pow (1:Q) n).trans (le_lat_uniform_pow (1:Q) n)

/-- Top and bottom inclusions through T. -/
structure Edge (n : ℕ) (T : ℝ) (lo hi : ℝ → G) : Prop where
  lower : SubTo T (fun _ => rat (bot p ι n)) lo
  upper : SubTo T hi (fun _ => rat (top p ι n))

/-- Strengthened edge with thick brackets in the grid. -/
structure Margin (n : ℕ) (Λ : Period ι) (T C : ℝ) (lo hi : ℝ → G) : Prop
    extends Edge n T lo hi where
  bracket : (env p Λ n).Bracket C lo hi

variable {α : Type} {c : α → Cell p.val ι} {k : ℕ}

/-- Ribbon center compatible with trajectory, number of cells bounded. -/
structure Spine (c : α → Cell p ι) (z : Traj p ι) (k : ℕ)
    (r : ℝ → Clasp p ι α) : Prop where
  step : StepOn r (slit p)
  fit (u) : u ∈ slit p → (r u).Fit c
  mid : (fun u => (r u).mid) = z.M
  count (u) : u ∈ slit p → (r u).hot.length + (r u).cold.length ≤ k

abbrev lo (r : ℝ → Clasp p ι α) := fun u => (r u).last
abbrev hi (r : ℝ → Clasp p ι α) := fun u => (r u).first

namespace Spine

variable {r : ℝ → Clasp p.val ι α} {z : Traj p ι} (h : Spine c z k r)
include h

lemma edge (T : ℝ) : ∀ᶠ n in atTop, Edge n T (lo r) (hi r) := by
  filter_upwards [eventually_bounds (p:=p) 1 (h.step.map Clasp.first) T,
    eventually_bounds (p:=p) 1 (h.step.map Clasp.last) T] with n a b
  rw [mul_one, mul_one] at a b
  exact ⟨b.lower, a.upper⟩

private lemma widen {g b : Q} {t : ℝ} (ht : 0 < t) (hb : Bounds g b z.M t) :
    let g' := (uniform p ι ^ k)⁻¹ * g
    let b' := uniform p ι ^ k * b
    ∃ d > 0, Bounds g' b' (lo r) d ∧ Bounds g' b' (hi r) d := by
  intro g' b'
  have le := (lat_uniform_pow b k).trans (hb.le.trans (le_lat_uniform_pow g k))
  have sh (u) (hu : u ∈ slit p) :
      Shallow (rat b') (r u).last ∧ Shallow (r u).last (r u).first ∧
      Shallow (r u).first (rat g') := by
    have hl := Shallow.of_to ht hb.lower hu
    have hg := Shallow.of_to ht hb.upper hu
    rw [← h.mid] at hl hg
    have f := h.fit u hu
    have n := h.count u hu
    refine ⟨?_, Shallow.of_deck (f.tail.last_le_first.trans f.head.last_le_first), ?_⟩
    · rw [show rat b' = pl ^ k * rat b by rw [← map_pow, ← map_mul]]
      exact (hl.left _).trans (Shallow.ribbon f.tail k ((Nat.le_add_left ..).trans n))
    · rw [show rat g' = (pl ^ k)⁻¹ * rat g by rw [← map_pow, ← map_inv, ← map_mul]]
      have q := Shallow.ribbon f.head k ((Nat.le_add_right ..).trans n)
      simpa [Clasp.head] using (q.trans hg).left (pl ^ k)⁻¹
  have a := Shallow.bounds (h.step.map Clasp.last) le fun u hu =>
    ⟨(sh u hu).1, (sh u hu).2.1.trans (sh u hu).2.2⟩
  have bnd := Shallow.bounds (h.step.map Clasp.first) le fun u hu =>
    ⟨(sh u hu).1.trans (sh u hu).2.1, (sh u hu).2.2⟩
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and ((a.and bnd).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0)))).exists

private lemma thick {K C : ℝ} (hz : z.Bounded K) (hc : K * (p.val:ℝ) ^ k ≤ C) :
    ∃ g b : Q, (z.Λ.atP g).Thick C ∧ (z.Λ.atP b).Thick C ∧
      ∃ d > 0, Bounds g b (lo r) d ∧ Bounds g b (hi r) d := by
  obtain ⟨t, ht, g, b, hb, h₁, h₂⟩ := hz
  refine ⟨_, _, Thick.mono ?_ hc, Thick.mono ?_ hc, h.widen ht hb⟩
  · simpa using h₁.scale (-(k:ℤ))
  · simpa using h₂.scale (k:ℤ)

end Spine

lemma eventually_bot (g : Q) : ∀ᶠ n in atTop, lat (bot p ι n) ≤ lat g := by
  simpa [bot] using eventually_lat_uniform_pow 1 g

lemma eventually_top (g : Q) : ∀ᶠ n in atTop, lat g ≤ lat (top p ι n) := by
  filter_upwards [eventually_lat_uniform_pow g 1] with n h
  rw [← lat_mul_le_mul (d:=bot p ι n), top, mul_inv_cancel]
  exact h

lemma margins {β : Type*} (z : β → Traj p ι)
    (r : β → ℝ → Clasp p ι α) {K T C : ℝ}
    (h : ∀ x, Spine c (z x) k (r x))
    (hz : ∀ x, (z x).Bounded K) (ht : 0 < T) (hc : K * (p.val:ℝ) ^ k ≤ C)
    (he : ∀ᶠ n in atTop, ∀ x, Edge n T (lo (r x)) (hi (r x))) :
    ∀ᶠ n in atTop, ∀ x, Margin n (z x).Λ T C (lo (r x)) (hi (r x)) := by
  obtain ⟨n₀, h₀⟩ := he.exists
  obtain ⟨N, hn⟩ := lat_gap p ι C
  let s := uniform p ι ^ N
  filter_upwards [he, eventually_bot (s * bot p ι n₀),
    eventually_top (s⁻¹ * top p ι n₀)] with n edge bot_le le_top
  intro x
  obtain ⟨g, b, a, l, d, hd, L, U⟩ := (h x).thick (hz x) hc
  have gap : lat (s * g) ≤ lat b := hn L.le a l
  have hu : 0 ∈ slit p := ⟨neg_lt_zero.mpr (logP_pos p), le_rfl⟩
  refine ⟨edge x, ⟨⟨(z x).Λ, g, b⟩, ⟨rfl, ?_, ?_⟩, ⟨a, l⟩, d, hd, L, U⟩⟩
  · refine le_trans ?_ le_top
    rw [← lat_mul_le_mul (d:=s), mul_inv_cancel_left]
    exact gap.trans ((Shallow.rat_iff ..).mp
      ((Shallow.of_to hd U.lower hu).trans (Shallow.of_to ht (h₀ x).upper hu)))
  · exact bot_le.trans (le_trans (lat_mul_le_mul.mpr
      ((Shallow.rat_iff ..).mp ((Shallow.of_to ht (h₀ x).lower hu).trans
        (Shallow.of_to hd L.upper hu)))) gap)

lemma Spine.margin {z : Traj p ι} {r} (h : Spine c z k r) {K T C : ℝ}
    (hz : z.Bounded K) (ht : 0 < T) (hc : K * (p.val:ℝ) ^ k ≤ C) :
    ∀ᶠ n in atTop, Margin n z.Λ T C (lo r) (hi r) := by
  have e := (h.edge T).mono (fun _ a (_ : Unit) => a)
  exact (margins (fun _ => z) (fun _ => r) (fun _ => h) (fun _ => hz) ht hc e).mono
    fun _ g => g ()

lemma rate_eq {z : Traj p ι} (hz : z.Sane) (g : Q) :
    rate g z.M = -(z.Λ.atP g).logVol := by
  let := degreeAPI p
  have hm := hz.mean
  rw [Traj.mean, Period.offVol] at hm
  have hd : ld g = -((deg (rat g):ℝ) * logP p) := by
    rw [ld, Padic.norm_eq_zpow_neg_valuation (GeneralLinearGroup.det g).ne_zero,
      log_zpow, Int.cast_neg, deg_rat, logP, neg_mul]
    rfl
  rw [rate, Period.logVol_atP, hd]
  linarith only [hm]

private lemma gap {E : Traj.Env p ι} {x y : E.Shell}
    (h : ∀ u ∈ slit p, x u ≤ y u) : E.geom.gap x y = 0 := by
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  rw [boxGap, boxOut_zero (h u hu), ENNReal.toReal_zero, mul_zero]

/-- Height of clasp included in both windows. -/
structure Room (T B h : ℝ) : Prop where
  nonneg : 0 ≤ h
  small : h + h ≤ B
  range : B ≤ T

variable {T B h C : ℝ} {n : ℕ} {z : Traj p ι} {r : ℝ → Clasp p.val ι α}

lemma Room.bot_nonneg (h : Room T B h) : 0 ≤ B :=
  (add_nonneg h.nonneg h.nonneg).trans h.small

variable [ClaspAPI p.val] (hr : Room T B h) (hs : Spine c z k r)
    (hm : Margin n z.Λ T C (lo r) (hi r))
include hr hs hm

lemma Spine.exactness :
    Clasp.Exact r c (top p ι n) (bot p ι n) T B h k := by
  apply ClaspAPI.exactness
  refine ⟨hs.step, hs.fit, Grid.le n, hm.lower, hm.upper, fun u hu => ?_,
    Nat.cast_nonneg k, hr.nonneg, hr.small, hr.range⟩
  exact_mod_cast hs.count u hu

lemma Spine.holds (hz : z.Sane) {d} (hd : Clasp.Spaced r c h d) :
    (env p z.Λ n).HoldsAt C z
      (Clasp.warm r c (top p ι n) (bot p ι n) T B d)
      (Clasp.pad p ι k * h) T B := by
  have ex := hs.exactness hr hm
  have e := ex.ready hd
  rw [hs.mid, rate_eq hz] at e
  refine ⟨⟨rfl, hs.mid ▸ ex.mid⟩, e, ?_⟩
  obtain ⟨F, hf, hk, s, s0, l, u⟩ := hm.bracket
  have a := ex.sandwich hd hr.range le_rfl
  have b := ex.sandwich hd le_rfl hr.range
  exact ⟨hi r, lo r, ⟨F, hf, hk, s, s0, u, l⟩,
    ⟨hr.bot_nonneg.trans hr.range, e.upper, ex.first, ex.last,
      gap fun _ h => (a _ h).2, gap fun _ h => (a _ h).1⟩,
    ⟨hr.bot_nonneg, e.lower, ex.first.mono hr.range, ex.last.mono hr.range,
      gap fun _ h => (b _ h).2, gap fun _ h => (b _ h).1⟩⟩

end Grid

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
