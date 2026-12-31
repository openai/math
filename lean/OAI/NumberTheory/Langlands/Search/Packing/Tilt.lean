module

public import OAI.NumberTheory.Langlands.Search.Packing.Rank
public import OAI.NumberTheory.Langlands.Search.GaussLaw

/-!
# Gaussian leaf estimates

The packing and tilt argument. Each leaf has two joint laws: one includes the
score for a test and the other includes the witness score. The leaf checks a spike
in a query statistic approximating the witness score.

* The variance of the discrepancy is assumed tiny enough to absorb its tail
  error even over *all leaves*.
* For the tilt by statistic + test variable we cannot afford such a union bound.
  We slightly adjust the induced shift to that specified by covariances with
  witness + test variables. For this adjustment we again only pay a discrepancy
  tail per leaf and an absolute factor. With the new shift we can pack leaves
  consistently for each witness.

See `Scene.bound`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Packing
open MeasureTheory

@[expose] public section

/-- Parameters for the error estimates. -/
structure Caps where
  /-- Large deviation threshold squared. -/
  t2 : ℝ
  /-- Threshold offset. -/
  z : ℝ
  /-- Spike and forecast slack. -/
  ε : ℝ
  /-- Variance bound for the discrepancy of spike statistic and witness. -/
  v : ℝ
  /-- Variance bound for test variable. -/
  M : ℝ
  /-- Scale for test variable. -/
  Λ : ℝ

namespace Caps

variable (c : Caps)

structure Valid : Prop where
  ε_pos : 0 < c.ε
  ε_le : c.ε ≤ 1
  v_pos : 0 < c.v
  v_le : c.v ≤ 1
  Λ_pos : 0 < c.Λ

def spike : ℝ := c.t2 + c.z

def rate : ℝ := -(c.t2 / 2) - c.z + c.M / 2 - c.ε * c.Λ

def rare : ℝ := Real.exp (-(c.ε ^ 2) / (2 * c.v))

/-- Overall loss over the given number of leaves and tags. -/
def loss (leaves tags : ℕ) : ℝ :=
  (1 + Real.exp c.rate) * c.rare * leaves + (Real.exp c.rate * Real.exp 2) * tags

end Caps

structure Scene (Q Tag S : Type) where
  caps : Caps
  /-- Common queries via their threshold cuts. -/
  cut : Q → ℝ → S
  kernel : Q → Q → ℝ
  /-- Per-tag target shifts. -/
  shift : Tag → Q → ℝ
  pool : S
  /-- Test cuts by threshold. -/
  target : ℝ → S

variable {Q Tag S : Type} [CompleteLattice S] [Ranked S] {p : Finset Q}

/-- A joint Gaussian grid and scaling for its extra observable. -/
structure Probe (S : Type) [CompleteLattice S] [Ranked S] (p : Finset Q) where
  grid : Grid (JointView p) S
  joint : Joint grid.law (fun i x => x i)
  scale : ℝ
  pos : 0 < scale

namespace Probe

variable (g : Probe S p)

abbrev Var := g.joint.gSpace.Var

def query (i : p) : g.Var := g.joint.var (some i)

def extra : g.Var := g.scale • g.joint.var none

def high (a : ℝ) : Set (JointView p) := {x | a ≤ g.extra x}

lemma upper (a) : UpperEvent (g.high a) :=
  ⟨measurableSet_le measurable_const g.extra.measurable,
    fun _ _ h hx => le_trans hx (mul_le_mul_of_nonneg_left (h none) g.pos.le)⟩

end Probe

variable (s : Scene Q Tag S) (event : Set (View p))

/-- Properties common to both probes. -/
structure Scene.Aligned (g : Probe S p) (A : g.Var) : Prop where
  captures : Captures s.cut g.grid
  cov (i j) : (g.query i).cov (g.query j) = s.kernel i j
  spike (x) : obs x ∈ event → s.caps.spike + s.caps.ε ≤ A x

/-- Leaf certificate. Typically the two spike variables are read by the same
linear formula in the queries. -/
structure Cert (tag : Tag) (mass κ : ℝ) where
  test : Probe S p
  wit : Probe S p
  A : test.Var
  B : wit.Var
  test_ok : s.Aligned event test A
  wit_ok : s.Aligned event wit B
  test_cut (t) : test.grid.cut (test.high (s.caps.Λ * t)) = s.target t
  wit_cut : wit.grid.cut (wit.high s.caps.spike) ≤ s.pool
  prob : mass ≤ test.grid.law.real (obs ⁻¹' event)
  common (i) : A.cov (test.query i) = B.cov (wit.query i)
  offset (i) : wit.extra.cov (wit.query i) + test.extra.cov (test.query i) = s.shift tag i
  test_var : test.extra.cov test.extra ≤ s.caps.M
  spike_var : A.cov A = s.caps.t2
  tiny : (B - wit.extra).cov (B - wit.extra) ≤ s.caps.v
  forecast : A.cov test.extra ≤ s.caps.Λ * (κ + s.caps.ε)

end

/-! Small discrepancy shift. -/

open GSpace.Var

private lemma small_tilt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : GSpace μ} (Z : G.Var) {c : Caps} (hc : c.Valid)
    (hv : Z.cov Z ≤ c.v)
    {E : Set Ω} (he : MeasurableSet E) :
    (μ.tilted Z).real E ≤ Real.exp 2 * μ.real E + c.rare := by
  have := G.prob
  have := Z.tilted_prob
  let F := E ∩ {x | Z x < 2}
  have mf : MeasurableSet F := he.inter (measurableSet_lt Z.measurable measurable_const)
  have sub : E ⊆ F ∪ {x | 2 ≤ Z x} := by
    intro x hx
    rcases lt_or_ge (Z x) 2 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add ?_ ?_))
  · have h (x) (hx : x ∈ F) : Z x - Z.cov Z / 2 ≤ 2 :=
      le_trans (sub_le_self _ (div_nonneg Z.cov_nonneg (by norm_num))) (le_of_lt hx.2)
    rw [mul_comm]
    exact (Z.tilted_le mf 2 h).trans (mul_le_mul_of_nonneg_right
      (measureReal_mono Set.inter_subset_left) (Real.exp_pos _).le)
  · have m : MeasurableSet {x : Unit → ℝ | 2 ≤ x ()} :=
      measurableSet_le measurable_const (measurable_pi_apply ())
    refine (Z.tilted_event (fun _ => Z) m).trans_le ((measureReal_mono ?_).trans
      (Z.tail_le hc.ε_pos.le hc.v_pos hv))
    intro x hx
    change 2 ≤ Z x + Z.cov Z at hx
    show c.ε ≤ Z x
    linarith only [hc.ε_le, hc.v_le, hv, hx]

variable {Q Tag S : Type} [CompleteLattice S] [Ranked S]
  {s : Scene Q Tag S} {p : Finset Q}

/-! Consistency of shifted query laws. -/

private def slide (f : Q → ℝ) (x : JointView p) (i : p) : ℝ :=
  obs x i + f i

private lemma measurable_slide (f : Q → ℝ) :
    Measurable (slide (p := p) f) := by
  unfold slide; fun_prop

private lemma cell_pull {p' : Finset Q} (h : p' ⊆ p) {t} (ht : Allowed p' t)
    (x : View p) :
    x ∈ cell p t ↔ (fun i : p' => x ⟨i, h i.property⟩) ∈ cell p' t := by
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [get_eq x (h (ht _ hu)), get_eq _ (ht _ hu)]

private lemma shift_cell {p' : Finset Q} (g : Probe S p) (f : Q → ℝ)
    (h : p' ⊆ p) {t} (ht : Allowed p' t) :
    (g.grid.law.map (slide f)).real (cell p t) =
      g.grid.law.real {x | (fun i : p' => g.query ⟨i, h i.property⟩ x + f i) ∈ cell p' t} := by
  rw [prob_map _ (measurable_slide _) (measurable_cell _)]
  congr 1
  ext
  exact cell_pull h ht _

namespace Cert

variable {E : Set (View p)} {tag : Tag} {m κ : ℝ} (d : Cert s E tag m κ)

private def shifted : Measure (View p) := d.wit.grid.law.map (slide (s.shift tag))

private lemma shifted_prob : IsProbabilityMeasure d.shifted := by
  have := d.wit.joint.prob
  exact (Measure.isProbabilityMeasure_map_iff (measurable_slide _).aemeasurable).mpr inferInstance

private lemma consistent {p' : Finset Q} {E' : Set (View p')} {tag' : Tag} {m' κ' : ℝ}
    (e : Cert s E' tag' m' κ') (eq : tag = tag')
    (t : Log Q) (h : Allowed p t) (h' : Allowed p' t) :
    d.shifted.real (cell p t) = e.shifted.real (cell p' t) := by
  classical
  subst tag'
  let r := p ∩ p'
  have hr : r ⊆ p := Finset.inter_subset_left
  have hr' : r ⊆ p' := Finset.inter_subset_right
  have ht : Allowed r t := fun u hu => Finset.mem_inter.mpr ⟨h _ hu, h' _ hu⟩
  rw [shifted, shifted, shift_cell _ _ hr ht, shift_cell _ _ hr' ht]
  have me : MeasurableSet {x : View r | (fun i => x i + s.shift tag i) ∈ cell r t} :=
    (measurable_cell _).preimage (by fun_prop)
  exact GSpace.prob_eq (fun i : r => d.wit.query ⟨i, hr i.property⟩)
    (fun i : r => e.wit.query ⟨i, hr' i.property⟩)
    (fun _ _ => by rw [d.wit_ok.cov, e.wit_ok.cov]) me

/-! Local errors. -/

variable (hs : s.caps.Valid) (me : MeasurableSet E)

include hs in
private lemma wit_err :
    below d.wit.grid E (d.wit.high s.caps.spike) ≤ s.caps.rare := by
  refine le_trans (measureReal_mono ?_)
    ((d.B - d.wit.extra).tail_le hs.ε_pos.le hs.v_pos d.tiny)
  rintro x ⟨hx, h⟩
  have low : d.wit.extra x < s.caps.spike := lt_of_not_ge h
  change s.caps.ε ≤ d.B x - d.wit.extra x
  linarith only [d.wit_ok.spike _ hx, low]

include hs me in
private lemma tilt_err :
    (d.test.grid.law.tilted (d.A + d.test.extra)).real (obs ⁻¹' E) ≤
      Real.exp 2 * d.shifted.real E + s.caps.rare := by
  let Z := d.A + d.test.extra
  let f := s.shift tag
  let g (i) := Z.cov (d.test.query i)
  let D := d.B - d.wit.extra
  have split (i) : g i = D.cov (d.wit.query i) + f i := by
    unfold g Z D f
    rw [cov_add_left, d.common, cov_sub_left, ← d.offset]
    ring
  have mg : MeasurableSet {x : View p | (fun i => x i + g i) ∈ E} :=
    me.preimage (by fun_prop)
  have mf : MeasurableSet {x : View p | (fun i => x i + f i) ∈ E} :=
    me.preimage (by fun_prop)
  calc
    _ = d.test.grid.law.real {x | (fun i => d.test.query i x + g i) ∈ E} :=
      Z.tilted_event d.test.query me
    _ = d.wit.grid.law.real {x | (fun i => d.wit.query i x + g i) ∈ E} :=
      GSpace.prob_eq _ _ (fun _ _ => by rw [d.test_ok.cov, d.wit_ok.cov]) mg
    _ = (d.wit.grid.law.tilted D).real ((slide f) ⁻¹' E) := by
      simp only [split, ← add_assoc]
      exact (D.tilted_event d.wit.query mf).symm
    _ ≤ _ := by
      rw [shifted, prob_map _ (measurable_slide _) me]
      exact small_tilt D hs d.tiny (me.preimage (measurable_slide _))

include hs me in
private lemma local_bound {t : ℝ} (ht : κ + 2 * s.caps.ε ≤ t) :
    m ≤ (below d.test.grid E (d.test.high (s.caps.Λ * t)) -
        below d.wit.grid E (d.wit.high s.caps.spike)) +
      ((1 + Real.exp s.caps.rate) * s.caps.rare +
        (Real.exp s.caps.rate * Real.exp 2) * d.shifted.real E) := by
  let Z := d.A + d.test.extra
  have := Z.tilted_prob
  let bad := (obs ⁻¹' E) ∩ d.test.high (s.caps.Λ * t)
  have mh := (d.test.upper (s.caps.Λ * t)).meas
  have mb : MeasurableSet bad := (me.preimage obs_measurable).inter mh
  have ex (x) (hx : x ∈ bad) : -s.caps.rate ≤ Z x - Z.cov Z / 2 := by
    have spike := d.test_ok.spike _ hx.1
    have e : s.caps.Λ * (κ + 2 * s.caps.ε) ≤ d.test.extra x :=
      (mul_le_mul_of_nonneg_left ht hs.Λ_pos.le).trans hx.2
    unfold Z
    rw [GSpace.Var.add_apply, cov_add_left, cov_add_right, cov_add_right,
      cov_comm d.test.extra d.A, d.spike_var]
    unfold Caps.spike at spike
    unfold Caps.rate
    linarith only [hs.ε_pos, spike, e, d.forecast, d.test_var]
  have bd := (Z.le_tilted mb _ (.of_forall ex)).trans
    ((measureReal_mono Set.inter_subset_left).trans (d.tilt_err hs me))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at bd
  have eq : below d.test.grid E (d.test.high (s.caps.Λ * t)) +
      d.test.grid.law.real bad = d.test.grid.law.real (obs ⁻¹' E) :=
    measureReal_sdiff_add_inter mh
  linarith only [eq, d.prob, bd, d.wit_err hs]

end Cert

/-! Sum on a separated system. -/

namespace Scene

variable [Fintype Tag] {ι : Type} {L : Leaves ι Q} (sep : L.Separated)
  {tag : ι → Tag} {mass κ : ι → ℝ}

include sep in
private lemma shift_sum
    (d : ∀ i, Cert s (L.event i) (tag i) (mass i) (κ i)) (A : Finset ι) :
    ∑ i ∈ A, (d i).shifted.real (L.event i) ≤ Fintype.card Tag := by
  classical
  have : ∀ i, IsProbabilityMeasure (d i).shifted := fun i => (d i).shifted_prob
  rw [← Finset.sum_fiberwise A tag]
  calc
    _ ≤ ∑ _t : Tag, (1 : ℝ) := by
      refine Finset.sum_le_sum fun t _ => Leaves.prob_le_one sep _ _ ?_
      intro i hi j hj
      exact (d i).consistent (d j)
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    _ = _ := by simp

/-- The tilted packing estimate for a system of separated leaves.

On the leaves forecasting strictly below the given threshold (after slack), their
certified mass can be charged to the gap, up to the overall loss.
-/
public lemma bound [CutOK S] [Fintype ι] (s : Scene Q Tag S)
    (hs : s.caps.Valid)
    {L : Leaves ι Q} (sep : L.Separated)
    (tag : ι → Tag) (mass κ : ι → ℝ)
    (cert : ∀ i, Nonempty (Cert s (L.event i) (tag i) (mass i) (κ i))) (t : ℝ) :
    ∑ i, (if κ i + 2 * s.caps.ε < t then mass i else 0) ≤
      gap s.pool (s.target t) + s.caps.loss (Fintype.card ι) (Fintype.card Tag) := by
  let d (i) := (cert i).some
  let A := Finset.univ.filter fun i => κ i + 2 * s.caps.ε < t
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum (s := A) fun i hi =>
    (d i).local_bound hs (L.meas i) (le_of_lt (Finset.mem_filter.mp hi).2)).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · exact pack_gap sep A _ _ s.cut _ _ _ _
      (fun i => (d i).test.upper _) (fun i => (d i).wit.upper _)
      (fun i => (d i).test_ok.captures) (fun i => (d i).wit_ok.captures)
      (fun i => (d i).test_cut _) (fun i => (d i).wit_cut)
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, mul_comm (A.card : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_univ _)) (by unfold Caps.rare; positivity))
      (mul_le_mul_of_nonneg_left (shift_sum sep d A) (by positivity))

end Scene
end OAI.NumberTheory.Langlands.Search.Packing
