module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.OneVariable

/-!
# Convergence on punctured disks

We only need (formal) Laurent series, finitely many negative coefficients.
At the origin, regularity is the additional condition.

Builds on VolumeComparison.Puiseux (including notation conventions; modifications)
and OAI.NumberTheory.Transcendence.MumfordTate.Laurent. No rigid machinery here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open VolumeComparison LaurentSeries

variable {K R : Type} [NormedField K] [CommRing R]

/-- Absolute convergence at x, with regularity if x = 0. -/
def Reads (f : K⸨X⸩) (x : K) : Prop :=
  Puiseux.Absolute (.id K) (fun _ => x) (Puiseux.strand f)

lemma reads_iff (f : K⸨X⸩) (x : K) :
    Reads f x ↔ (x = 0 → f.HasOrder 0) ∧ Summable (fun n => ‖f.coeff n * x ^ n‖) :=
  Puiseux.absolute_strand ..

def here (f : K⸨X⸩) (x : K) : K :=
  ∑' n, f.coeff n * x ^ n

lemma Reads.summable {f : K⸨X⸩} {x : K} (h : Reads f x) :
    Summable (fun n => ‖f.coeff n * x ^ n‖) :=
  ((reads_iff ..).mp h).2

lemma Reads.hasSum [CompleteSpace K] {f : K⸨X⸩} {x : K} (h : Reads f x) :
    HasSum (fun n => f.coeff n * x ^ n) (here f x) :=
  h.summable.of_norm.hasSum

lemma here_eq (f : K⸨X⸩) (x : K) :
    here f x = Puiseux.eval (.id K) (fun _ => x) (Puiseux.strand f) :=
  (Puiseux.eval_strand (.id K) f (fun _ => x)).symm

variable {d d' : ℝ} {x : K} {f g : K⸨X⸩}

@[simp] lemma reads_zero : Reads 0 x := by simp [Reads]

@[simp] lemma reads_one : Reads 1 x := by simp [Reads]

lemma reads_C (c : K) : Reads (HahnSeries.C c) x := by
  rw [Reads, Puiseux.strand_C]
  exact Puiseux.absolute_C _

lemma reads_single (c : K) (n) (h : x = 0 → 0 ≤ n) :
    Reads (HahnSeries.single n c) x := by
  rw [Reads, Puiseux.strand_single]
  exact Puiseux.absolute_single _ fun _ => h

lemma Reads.add (hf : Reads f x) (hg : Reads g x) : Reads (f + g) x := by
  rw [Reads, map_add]
  exact Puiseux.Absolute.add hf hg

lemma Reads.mul (hf : Reads f x) (hg : Reads g x) : Reads (f * g) x := by
  rw [Reads, map_mul]
  exact Puiseux.Absolute.mul hf hg

lemma Reads.neg (hf : Reads f x) : Reads (-f) x := by
  rw [Reads, map_neg]
  exact Puiseux.Absolute.neg hf

@[simp] lemma here_zero : here 0 x = 0 := by simp [here_eq]

@[simp] lemma here_one : here 1 x = 1 := by simp [here_eq]

@[simp] lemma here_C (c : K) : here (HahnSeries.C c) x = c := by
  rw [here_eq, Puiseux.strand_C, Puiseux.eval_C, RingHom.id_apply]

@[simp] lemma here_single (c : K) (n : ℤ) :
    here (HahnSeries.single n c) x = c * x ^ n := by
  simp [here_eq, Puiseux.mon]

lemma here_add [CompleteSpace K] (hf : Reads f x) (hg : Reads g x) :
    here (f + g) x = here f x + here g x := by
  rw [here_eq, map_add, here_eq, here_eq, Puiseux.eval_add hf hg]

lemma here_mul [CompleteSpace K] (hf : Reads f x) (hg : Reads g x) :
    here (f * g) x = here f x * here g x := by
  rw [here_eq, map_mul, here_eq, here_eq, Puiseux.eval_mul hf hg]

@[simp] lemma reads_origin : Reads f 0 ↔ f.HasOrder 0 := by
  simp only [reads_iff, forall_const]
  exact and_iff_left (hasSum_single 0 (fun _ hn => by simp [zero_zpow _ hn])).summable

@[simp] lemma here_origin : here f 0 = f.coeff 0 := by
  rw [here, tsum_eq_single 0 (fun _ hn => by simp [zero_zpow _ hn])]
  simp

/-- Point of the punctured disk at threshold depth d. -/
def Deep (d : ℝ) (x : K) : Prop := x ≠ 0 ∧ ‖x‖ < Real.exp (-d)

lemma Deep.mono (hx : Deep d x) (h : d' ≤ d) : Deep d' x :=
  ⟨hx.1, hx.2.trans_le (Real.exp_le_exp.mpr (neg_le_neg h))⟩

lemma deep_iff : Deep d x ↔ x ≠ 0 ∧ d < -Real.log ‖x‖ :=
  and_congr_right fun h => by
    rw [← Real.log_lt_log_iff (norm_pos_iff.mpr h) (Real.exp_pos _), Real.log_exp]
    constructor <;> intro <;> linarith

lemma deep_pow (m : ℕ+) :
    Deep d (x ^ m.val) ↔ Deep (d / m.val) x := by
  simp [deep_iff, pow_ne_zero_iff m.pos.ne', div_lt_iff₀ (by positivity : (0:ℝ)<m.val),
    Real.log_pow, mul_comm]

/-- Converges on the punctured disk. -/
def Floats (f : K⸨X⸩) (d : ℝ) := ∀ ⦃x⦄, Deep d x → Reads f x

lemma Floats.mono (hf : Floats f d) (h : d ≤ d') : Floats f d' :=
  fun _ hx => hf (hx.mono h)

def water (K : Type) [NormedField K] (d : ℝ) : Subring K⸨X⸩ where
  carrier := {f | Floats f d}
  zero_mem' _ _ := reads_zero
  one_mem' _ _ := reads_one
  add_mem' hf hg _ hx := (hf hx).add (hg hx)
  neg_mem' hf _ hx := (hf hx).neg
  mul_mem' hf hg _ hx := (hf hx).mul (hg hx)

lemma floats_single (n) (c : K) : Floats (HahnSeries.single n c) d :=
  fun _ hx => reads_single c _ (fun h => (hx.1 h).elim)

def sample [CompleteSpace K] (hx : Deep d x) : water K d →+* K where
  toFun f := here f.val x
  map_zero' := here_zero
  map_add' f g := here_add (f.2 hx) (g.2 hx)
  map_one' := here_one
  map_mul' f g := here_mul (f.2 hx) (g.2 hx)

def FloatsAll (α : R →+* K⸨X⸩) (d : ℝ) : Prop := ∀ a, Floats (α a) d

variable {α : R →+* K⸨X⸩}

lemma FloatsAll.mono (h : FloatsAll α d) (le : d ≤ d') : FloatsAll α d' :=
  fun a => (h a).mono le

def FloatsAll.wrap (h : FloatsAll α d) : R →+* water K d :=
  α.codRestrict _ h

def FloatsAll.atPt [CompleteSpace K] (h : FloatsAll α d) (hx : Deep d x) : R →+* K :=
  (sample hx).comp h.wrap

lemma FloatsAll.atPt_apply [CompleteSpace K] (h : FloatsAll α d) (hx : Deep d x) (a) :
    h.atPt hx a = here (α a) x := rfl

variable (m : ℕ+)

private lemma coeff_exp_off {i : ℤ} (hi : i ∉ Set.range ((m.val : ℤ) * ·)) :
    (expand m f).coeff i = 0 := by
  apply coeff_expand_of_not_dvd
  rintro ⟨j, rfl⟩
  exact hi ⟨j, rfl⟩

lemma here_expand : here (expand m f) x = here f (x ^ m.val) := by
  rw [here, ← (mul_right_injective₀ (by positivity : (m.val : ℤ) ≠ 0)).tsum_eq]
  · simp [coeff_expand_mul, zpow_mul, here]
  intro i hi
  by_contra n
  exact hi (by simp [coeff_exp_off m n])

lemma reads_expand : Reads (expand m f) x ↔ Reads f (x ^ m.val) := by
  rw [reads_iff, reads_iff, pow_eq_zero_iff m.pos.ne',
    ← (mul_right_injective₀ (by positivity : (m.val : ℤ) ≠ 0)).summable_iff]
  · have := hasOrder_expand_iff (x := f) (n := 0) m
    rw [mul_zero] at this
    simp [this, Function.comp_def, coeff_expand_mul, zpow_mul]
  intro i hi
  simp [coeff_exp_off m hi]

lemma Floats.expand (hf : Floats f d) : Floats (expand m f) (d / m.val) :=
  fun _ hx => (reads_expand m).mpr (hf ((deep_pow m).mpr hx))

lemma floats_expand [IsAlgClosed K] :
    Floats (expand m f) (d / m.val) ↔ Floats f d := by
  refine ⟨fun h x hx => ?_, (·.expand m)⟩
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x m.pos
  exact (reads_expand m).mp (h ((deep_pow m).mp hx))

lemma FloatsAll.expand (h : FloatsAll α d) :
    FloatsAll ((expand m).toRingHom.comp α) (d / m.val) :=
  fun a => (h a).expand m

lemma reads_right (hx : x ≠ 0)
    (h : Summable (fun n : ℕ => ‖f.coeff n‖ * ‖x‖ ^ n)) : Reads f x := by
  rw [reads_iff, summable_int_iff_summable_nat_and_neg]
  refine ⟨fun h => (hx h).elim, by simpa using h, summable_of_hasFiniteSupport ?_⟩
  refine (Set.finite_Iic (-f.order).toNat).subset (fun n hn => ?_)
  rw [Set.mem_Iic]
  by_contra h
  have := (hasOrder_order f).coeff_eq_zero (by omega : -(n : ℤ) < f.order)
  exact hn (by simp [this])

lemma reads_of_bound {r C : ℝ} (h : ∀ n : ℕ, ‖f.coeff n‖ * r ^ n ≤ C)
    (hx : x ≠ 0) (hr : ‖x‖ < r) : Reads f x := by
  have rp := (norm_nonneg _).trans_lt hr
  refine reads_right hx (((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one rp).mpr hr)).mul_left C).of_nonneg_of_le (fun _ => by positivity) fun n => ?_)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos rp _), mul_right_comm]
  gcongr
  exact h _

lemma floats_of_bound {b : ℝ}
    (h : ∀ n : ℕ, ‖f.coeff n‖ ≤ Real.exp (b + d * n)) :
    Floats f d := by
  intro x hx
  apply reads_of_bound (C := Real.exp b) _ hx.1 hx.2
  intro n
  rw [← Real.exp_nat_mul, mul_neg, mul_comm _ d, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  exact h n

/-- Convergent and regular at the center. -/
def pond (K : Type) [NormedField K] (d : ℝ) : Subring K⸨X⸩ where
  carrier := {f | Floats f d ∧ f.HasOrder 0}
  zero_mem' := ⟨(water K d).zero_mem, hasOrder_zero _⟩
  one_mem' := ⟨(water K d).one_mem, hasOrder_one⟩
  add_mem' hf hg := ⟨(water K d).add_mem hf.1 hg.1, hf.2.add hg.2⟩
  mul_mem' hf hg := ⟨(water K d).mul_mem hf.1 hg.1, by simpa using hf.2.mul hg.2⟩
  neg_mem' hf := ⟨(water K d).neg_mem hf.1, hf.2.neg⟩

lemma mem_pond_iff :
    f ∈ pond K d ↔ ∀ x, ‖x‖ < Real.exp (-d) → Reads f x := by
  refine ⟨fun h x hx => ?_, fun h => ⟨fun x hx => h x hx.2, ?_⟩⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · exact reads_origin.mpr h.2
    exact h.1 ⟨h0, hx⟩
  exact reads_origin.mp (h 0 (by rw [norm_zero]; positivity))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
