module

public import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Deviation
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowAgreement
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Compact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

open Filter Places Tensor Tensor.Flat

abbrev Pool (p : Plan) (v : Profile) :=
  ∀ n b, JointMean (p.μ n) v (p.t n b)

abbrev Cost (p : Plan) (v : Profile) :=
  ∀ n b, Sample v (p.t n b) → ℝ

abbrev Collection (p : Plan) (v : Profile) (n : ℕ) :=
  ∀ s : p.P, ∀ b, {x : Sample v (p.t n b) // x.σ ∈ p.packet n s}

variable {p : Plan} {v : Profile}

structure Test (B : Pool p v) (c : Cost p v) : Prop where
  light : ∀ᶠ n in p.U, ∀ᶠ b in cloud, SampleLogBounded (c n b) ∧ ∀ x, 0 ≤ c n b x
  bound : p.Budget (fun n b => (B n b).arch (c n b))

def Pass (c : Cost p v) {n : ℕ} (xs : Collection p v n) : Prop :=
  ∀ s, ∀ᶠ b in cloud, c n b (xs s b) < 1 / p.h n ^ 6

/-- A drawing which passes each test eventually. -/
structure SelectedPlaces (B : Pool p v) where
  I : Type
  V : Ultrafilter I
  n : I → ℕ
  tends : Tendsto n V p.U
  xs : ∀ i, Collection p v (n i)
  passed (c : Cost p v) : Test B c → ∀ᶠ i in V, Pass c (xs i)

section

variable {B : Pool p v} {c d : Cost p v}

lemma Test.add (hc : Test B c) (hd : Test B d) :
    Test B (fun n b x => c n b x + d n b x) where
  light := by
    filter_upwards [hc.light, hd.light] with n cn dn
    filter_upwards [cn, dn] with b cb db
    exact ⟨cb.1.add db.1, fun x => add_nonneg (cb.2 x) (db.2 x)⟩
  bound := by
    simp only [mean_add]
    exact hc.bound.add hd.bound

lemma Test.join (hc : Test B c) (hd : Test B d) :
    ∃ e, Test B e ∧ ∀ᶠ n in p.U, ∀ xs : Collection p v n, Pass e xs → Pass c xs ∧ Pass d xs := by
  refine ⟨_, hc.add hd, ?_⟩
  filter_upwards [hc.light, hd.light] with n cn dn xs h
  constructor
  · intro s
    filter_upwards [dn, h s] with b db hb
    exact lt_of_le_of_lt (le_add_of_nonneg_right (db.2 _)) hb
  · intro s
    filter_upwards [cn, h s] with b cb hb
    exact lt_of_le_of_lt (le_add_of_nonneg_left (cb.2 _)) hb

private lemma spot (B : Pool p v) (n : ℕ) (s : p.P) (b : ℕ)
    {f : Sample v (p.t n b) → ℝ}
    (hf : SampleLogBounded f) (hn : ∀ x, 0 ≤ f x)
    (hb : (B n b).arch f ≤ p.h n ^ 4 / p.K n) :
    ∃ x : {x : Sample v (p.t n b) // x.σ ∈ p.packet n s}, f x < 1 / p.h n ^ 6 := by
  by_contra! bad
  let χ := (p.packet n s).indicator (fun _ => (1 : ℝ))
  have h6 := pow_pos (p.h_pos n) 6
  apply lt_irrefl (p.h n ^ 16 / p.K n)
  calc
    _ ≤ (p.μ n).mass (p.packet n s) := p.mass_h n s
    _ = (B n b).arch (fun x => χ x.σ) := ((B n b).project χ).symm
    _ ≤ (B n b).arch (fun x => f x * p.h n ^ 6) := by
      apply (B n b).mono (((ArchLogBounded.const 1).indicator _).comp _) (hf.mul_const _)
      intro x
      by_cases h : x.σ ∈ p.packet n s
      · rw [Set.indicator_of_mem h]
        exact (div_le_iff₀ h6).mp (bad ⟨x,h⟩)
      · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (hn x) h6.le
    _ ≤ p.h n ^ 4 / p.K n * p.h n ^ 6 := by
      rw [mean_mul_const]
      exact mul_le_mul_of_nonneg_right hb h6.le
    _ < _ := by
      rw [div_mul_eq_mul_div, ← pow_add]
      exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (p.one_lt_h n) (by decide)) (p.K_pos n)

lemma Test.feasible (hc : Test B c) :
    ∀ᶠ n in p.U, ∃ xs : Collection p v n, Pass c xs := by
  filter_upwards [hc.light, hc.bound.weak] with n hn he
  have per (s : p.P) :
      ∃ x : ∀ b, {x : Sample v (p.t n b) // x.σ ∈ p.packet n s},
        ∀ᶠ b in cloud, c n b (x b) < 1 / p.h n ^ 6 := by
    have : ∀ b, Nonempty {x : Sample v (p.t n b) // x.σ ∈ p.packet n s} := by
      intro b
      refine (spot B n s b (SampleLogBounded.const 0) (fun _ => le_rfl) ?_).nonempty
      rw [JointMean.const]
      exact div_nonneg (pow_pos (p.h_pos n) _).le (p.K_pos n).le
    refine ⟨fun b => Classical.epsilon (fun x => c n b x < 1 / p.h n ^ 6), ?_⟩
    filter_upwards [hn, he] with b h g
    exact Classical.epsilon_spec (spot B n s b h.1 h.2 g)
  choose xs h using per
  exact ⟨xs,h⟩

/-- Selection with a designated mandatory test. -/
lemma winners (hc : Test B c) : ∃ W : SelectedPlaces B, ∀ i, Pass c (W.xs i) := by
  let D := (n : ℕ) × {xs : Collection p v n // Pass c xs}
  let I := Shrink.{0} D
  let q : I ≃ D := (equivShrink _).symm
  let n (i : I) := (q i).1
  let xs (i : I) : Collection p v (n i) := (q i).2.1
  have basis : IsBasis
      (fun r : Set ℕ × Cost p v => r.1 ∈ p.U ∧ Test B r.2)
      (fun r => {i | n i ∈ r.1 ∧ Pass r.2 (xs i)}) := by
    refine ⟨⟨(_,c), univ_mem, hc⟩, ?_⟩
    rintro ⟨S,d⟩ ⟨T,e⟩ ⟨hS,hd⟩ ⟨hT,he⟩
    obtain ⟨g,hg,h⟩ := hd.join he
    refine ⟨((S ∩ T) ∩ _, g), ⟨inter_mem (inter_mem hS hT) h, hg⟩, ?_⟩
    rintro i ⟨⟨⟨s,t⟩,a⟩,pass⟩
    obtain ⟨p₁,p₂⟩ := a (xs i) pass
    exact ⟨⟨s,p₁⟩, ⟨t,p₂⟩⟩
  have : basis.filter.NeBot := by
    rw [basis.hasBasis.neBot_iff]
    rintro ⟨S,d⟩ ⟨hS,hd⟩
    obtain ⟨g,hg,h⟩ := hc.join hd
    have hs : ∀ᶠ n in p.U, n ∈ S := hS
    obtain ⟨n₀,⟨hn,h₀⟩,ys,pass⟩ := ((hs.and h).and hg.feasible).exists
    obtain ⟨pc,pd⟩ := h₀ ys pass
    obtain ⟨i,hi⟩ := q.surjective ⟨n₀,ys,pc⟩
    refine ⟨i, ?_⟩
    change (q i).1 ∈ S ∧ Pass d (q i).2.1
    rw [hi]
    exact ⟨hn,pd⟩
  let V := Ultrafilter.of basis.filter
  have event (S : Set ℕ) (hS : S ∈ p.U) (d : Cost p v) (hd : Test B d) :
      ∀ᶠ i in V, n i ∈ S ∧ Pass d (xs i) :=
    Ultrafilter.of_le _ (basis.hasBasis.mem_of_mem (i := (S,d)) ⟨hS,hd⟩)
  have tend : Tendsto n V p.U :=
    fun S hS => (event S hS c hc).mono fun _ h => h.1
  exact ⟨⟨I, V, n, tend, xs, fun d hd => (event _ univ_mem d hd).mono fun _ h => h.2⟩,
    fun i => (q i).2.2⟩

end

namespace SelectedPlaces

variable {B : Pool p v} (W : SelectedPlaces B)

/-- The resulting SelectedScales. -/
def foam : SelectedScales p where
  I := W.I
  V := W.V
  n := W.n
  tendsto := W.tends
  σ i s b := (W.xs i s b).1.σ
  mem i s b := (W.xs i s b).2
  price i s b := (W.xs i s b).1.P

lemma focus : W.foam.Focus := by
  intro c hc cheap
  let f : Cost p v := fun n b x => p.t n b * c n b (.arch x.σ)
  have test : Test B f := by
    constructor
    · exact hc.mono fun n hn => hn.mono fun b hb =>
        ⟨(hb.1.comp _).const_mul _, fun x => mul_nonneg (p.t_pos n b).le (hb.2 _)⟩
    · refine cheap.budget.mono (hc.mono fun n hn => hn.mono fun b hb => ?_)
      unfold f
      rw [mean_const_mul, (B n b).project (fun σ => c n b (.arch σ)), Law.mean_apply]
      apply mul_le_mul_of_nonneg_left _ (p.t_pos n b).le
      exact le_add_of_nonneg_right ((p.μ n).fin_nonneg hb.1.fin (fun _ => hb.2 _))
  exact (W.passed f test).mono fun _ h s => (h s).mono fun _ hb => hb.le

end SelectedPlaces

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

open Filter Places Tensor Tensor.Flat ModeTests

/-! ## Score row tests

We use the adèlic concentration estimate in `VolumeComparison.DeviationBound` at
step size `1 / K`, since the size regime `Fits` permits it.
The deviation of the scored row value from its frozen target,
divided by the dimension bound, clipped, will be a test cost.
-/

variable {p : Plan} {v : Profile}

private lemma budget_scale {x : ℕ → ℕ → ℝ}
    (hx : p.Bounded (fun n b => x n b * p.K n)) : p.Budget x := by
  obtain ⟨a,ha,h⟩ := hx.witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => (le_div_iff₀ (p.K_pos n)).mpr ?_⟩
  exact hb.trans (le_mul_of_one_le_right (zero_le_one.trans ha) (one_le_pow₀ (p.one_lt_h n).le))

private lemma budget_step : p.Budget (fun n _ => 1 / p.K n) :=
  budget_scale ⟨1, .of_forall fun n => .of_forall fun _ =>
    (div_mul_cancel₀ _ (p.K_pos n).ne').le⟩

private lemma budget_gap {d : ℕ → ℕ → ℝ} (hd : p.Fits d) :
    p.Budget (fun n b => p.t n b ^ 2 * Real.log (d n b) / (1 / p.K n)) :=
  budget_scale (hd.bounded.mono (.of_forall fun n => .of_forall fun b => by
    rw [one_div, div_inv_eq_mul]
    exact le_of_eq (by ring)))

section

variable {X : Type} [Fintype X]

private def refScore (v : Profile) (t : ℝ) (r : RowTest X) : ℝ :=
  r.g.coldTotal v .east (fun j => t * r.score j)

variable {t : ℝ}

private def value (r : RowTest X) (x : Sample v t) : ℝ :=
  (r.eval x.σ).total ⟨t, x.P, .east⟩

private def dev (r : RowTest X) (d : ℝ) (x : Sample v t) : ℝ :=
  min d |value r x - refScore v t r| / d

variable {r : RowTest X} {d e c : ℝ}

private lemma dev_unit (hd : 0 < d) (x : Sample v t) :
    dev r d x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (le_min hd.le (abs_nonneg _)) hd.le, (div_le_one hd).mpr (min_le_left ..)⟩

private lemma abs_le_of_dev (hd : 0 < d) {h : ℝ} (hh : 1 < h)
    {x : Sample v t} (hx : dev r d x < 1 / h ^ 6) :
    |value r x - refScore v t r| ≤ d / h ^ 6 := by
  rw [dev, div_lt_iff₀ hd, div_mul_eq_mul_div, one_mul, min_lt_iff] at hx
  refine (hx.resolve_left (not_lt_of_ge ?_)).le
  exact div_le_self hd.le (one_le_pow₀ hh.le)

private lemma compare_dev (hd : 0 < d) {h : ℝ} (hh : 2 ≤ h)
    {x y : Sample v t} (hx : dev r d x < 1 / h ^ 6) (hy : dev r d y < 1 / h ^ 6) :
    |value r x - value r y| ≤ d / h ^ 4 := by
  have h₁ : 1 < h := one_lt_two.trans_le hh
  refine (abs_sub_le _ (refScore v t r) _).trans ?_
  rw [abs_sub_comm _ (value r y)]
  refine (add_le_add (abs_le_of_dev hd h₁ hx) (abs_le_of_dev hd h₁ hy)).trans ?_
  have h₀ : 0 < h := zero_lt_one.trans h₁
  rw [show h ^ 6 = h ^ 2 * h ^ 4 by ring, ← add_div, ← div_div]
  apply div_le_div_of_nonneg_right _ (pow_pos h₀ _).le
  rw [← mul_two, div_le_iff₀ (pow_pos h₀ _)]
  exact mul_le_mul_of_nonneg_left (hh.trans (le_self_pow₀ h₁.le (by decide))) hd.le

private lemma mean_dev [VolumeComparison.DeviationBound] (ht : v.Tight) (hc : PeriodRelations.Score.Conic v) {μ : Places.Law}
    (b : JointMean μ v t) (hv : r.Valid μ d e c) {g : ℝ} (hg : 0 < g) :
    b.arch (dev r d) ≤ 1000000 *
      (t*c + g + t^2 * Real.log d/g + t + r.g.portLayout.rad + e) := by
  have hd := zero_lt_one.trans_le hv.one
  unfold dev
  rw [mean_div_const, div_le_iff₀ hd]
  refine (VolumeComparison.DeviationBound.compare ht hc b .east r hv.one hg (.of_at hv.score)
    hv.room hv.paid hv.small d).trans_eq ?_
  unfold VolumeComparison.error
  rw [mul_right_comm]

end

lemma SelectedPlaces.matched [VolumeComparison.DeviationBound] (ht : v.Tight) (hc : PeriodRelations.Score.Conic v)
    {B : Pool p v} (W : SelectedPlaces B) :
    Matched W.foam := by
  intro X _ r d e c hd he cheap valid
  let f : Cost p v := fun n b => dev (r n b) (d n b)
  have test : Test B f := by
    constructor
    · refine valid.mono fun n hn => hn.mono fun b hv => ?_
      have bounds (x) : f n b x ∈ Set.Icc (0:ℝ) 1 := dev_unit (zero_lt_one.trans_le hv.one) x
      exact ⟨SampleLogBounded.bdd 1 (fun x => (abs_of_nonneg (bounds x).1).trans_le (bounds x).2),
        fun x => (bounds x).1⟩
    · have tcost : p.Budget p.t := .tiny (.of_forall p.t_small)
      have rad := he.mono (valid.mono fun _ hn => hn.mono fun _ hv => hv.rad)
      refine ((((cheap.budget.add budget_step).add (budget_gap hd)).add tcost
        |>.add rad |>.add he).const_mul (by positivity : (0:ℝ) ≤ 1000000)).mono ?_
      exact valid.mono fun n hn => hn.mono fun b hv =>
        mean_dev ht hc (B n b) hv (one_div_pos.mpr (p.K_pos n))
  filter_upwards [W.passed f test, W.tends.eventually valid,
    W.tends.eventually (p.h_grows.eventually (eventually_ge_atTop 2))]
    with i pass ok big s s'
  filter_upwards [pass s, pass s', ok] with b hx hy hv
  exact compare_dev (zero_lt_one.trans_le hv.one) big hx hy

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw
