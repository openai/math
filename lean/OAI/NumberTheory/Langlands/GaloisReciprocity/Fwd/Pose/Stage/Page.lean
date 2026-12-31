module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples

/-!
# Summing samples in deep and shallow units

For a low box B, sum-window functional on arrays of lengths. Deep page
uses normalization exp(n); shallow uses Beta, with correspondingly scaled
depths. Then the total depth tends to B.mass. Also use shallow sum for
events at *deep* depths, small because clipped to the high slot.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

abbrev Row := Probe.Index × Nat.Primes

/-- Uniformly on the samples using B. -/
def samples (B : Box d.L) : Filter Row where
  sets := {s | ∀ᶠ i in d.q.flt, ∀ p ∈ d.q.samples d.U B i, (i,p) ∈ s}
  univ_sets := by
    simp only [mem_ofPred_eq] at *
    exact Eventually.of_forall fun _ _ _ => trivial
  sets_of_superset h st := by
    simp only [mem_ofPred_eq] at *
    exact Filter.Eventually.mono h fun _ hi p hp => st (hi p hp)
  inter_sets h k := by
    simp only [mem_ofPred_eq] at *
    exact (Filter.Eventually.and h k).mono fun _ i p hp => ⟨i.1 p hp, i.2 p hp⟩

variable (B : Box d.L)

theorem eventually_samples {P : Row → Prop} :
    (∀ᶠ t in d.samples B, P t) ↔
      ∀ᶠ i in d.q.flt, ∀ p ∈ d.q.samples d.U B i, P (i,p) := Iff.rfl

theorem samples_tendsto : Tendsto Prod.fst (d.samples B) d.q.flt := by
  intro s hs
  exact (show ∀ᶠ i in d.q.flt, i ∈ s from hs).mono fun _ h _ _ => h

theorem samples_mem : ∀ᶠ t in d.samples B, t.2 ∈ d.U :=
  (d.eventually_samples _).mpr (Eventually.of_forall fun _ _ h => Probe.sample_mem h)

/-- Relative width between shallow and deep. -/
def factor (i) := (d.q.high i).mass

theorem factor_pos (i) : 0 < d.factor i := (d.q.high i).mass_pos

theorem factor_small : Tendsto d.factor d.q.flt (𝓝 0) := d.probe.mass

/-- Two pages per box. -/
inductive Page where
  | deep (B : Box d.L)
  | thin (B : Box d.L)

abbrev deep : d.Page := .deep B
abbrev thin : d.Page := .thin B

namespace Page

variable {d}

def slot : d.Page → Box d.L
  | .deep B | .thin B => B

def scale : d.Page → Probe.Index → ℝ
  | .deep _ => Probe.scale
  | .thin _ => d.q.beta

def depth : d.Page → Row → ℝ
  | .deep B, t => d.q.depth B t.1 t.2
  | .thin B, t => d.factor t.1 * d.q.depth B t.1 t.2

variable (J : d.Page)

theorem scale_pos (i) : 0 < J.scale i := by
  cases J with
  | deep => exact Probe.scale_pos _
  | thin => exact Probe.beta_pos ..

abbrev samples := d.samples J.slot

def amount (f : Row → ℝ) (i : Probe.Index) : ℝ :=
  (∑ p ∈ d.q.samples d.U J.slot i, f (i,p)) / J.scale i

def Mass (f : Row → ℝ) (x : ℝ) : Prop :=
  Tendsto (J.amount f) d.q.flt (𝓝 x)

def value (f : Row → ℝ) : ℝ := limUnder d.q.flt (J.amount f)

variable {J} {f g : Row → ℝ} {x y : ℝ}

private theorem amount_le (h : f ≤ᶠ[J.samples] g) : J.amount f ≤ᶠ[d.q.flt] J.amount g :=
  ((d.eventually_samples _).mp h).mono fun i hi =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum hi) (J.scale_pos i).le

theorem mass_zero (J : d.Page) : J.Mass (fun _ => 0) 0 := by
  unfold Mass amount; simp

namespace Mass

theorem eq (hf : J.Mass f x) : J.value f = x := Tendsto.limUnder_eq hf

theorem unique (hf : J.Mass f x) (hg : J.Mass f y) : x = y := tendsto_nhds_unique hf hg

theorem le (hf : J.Mass f x) (hg : J.Mass g y)
    (h : ∀ᶠ t in J.samples, f t ≤ g t) : x ≤ y :=
  le_of_tendsto_of_tendsto hf hg (amount_le h)

theorem squeeze {u} (hf : J.Mass f x) (hg : J.Mass g x)
    (h : ∀ᶠ t in J.samples, f t ≤ u t ∧ u t ≤ g t) :
    J.Mass u x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
    (amount_le (h.mono fun _ => And.left)) (amount_le (h.mono fun _ => And.right))

theorem congr (hf : J.Mass f x) (h : ∀ᶠ t in J.samples, f t = g t) : J.Mass g x :=
  hf.squeeze hf (h.mono fun _ i => ⟨i.le,i.ge⟩)

theorem add (hf : J.Mass f x) (hg : J.Mass g y) : J.Mass (fun t => f t + g t) (x+y) := by
  exact (Tendsto.add hf hg).congr fun _ => by simp [amount, Finset.sum_add_distrib, add_div]

theorem sub (hf : J.Mass f x) (hg : J.Mass g y) : J.Mass (fun t => f t - g t) (x-y) := by
  exact (Tendsto.sub hf hg).congr fun _ => by simp [amount, Finset.sum_sub_distrib, sub_div]

theorem mul (hf : J.Mass f x) {u : Probe.Index → ℝ}
    (hu : Tendsto u d.q.flt (𝓝 y)) : J.Mass (fun t => f t * u t.1) (x*y) := by
  refine (Tendsto.mul hf hu).congr fun i => ?_
  simp only [amount, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem mul_const (hf : J.Mass f x) (a : ℝ) :
    J.Mass (fun t => f t * a) (x*a) := hf.mul (u := fun _ => a) tendsto_const_nhds

theorem const_mul (a : ℝ) (hf : J.Mass f x) : J.Mass (fun t => a * f t) (a*x) := by
  simpa only [mul_comm a] using hf.mul_const a

/-- Existence since probes are ultrafilters. -/
theorem smaller (hg : J.Mass g y) (h : ∀ᶠ t in J.samples, 0 ≤ f t ∧ f t ≤ g t) :
    J.Mass f (J.value f) := by
  have m : ∀ᶠ i in d.q.flt, J.amount f i ∈ Set.Icc 0 (y+1) := by
    filter_upwards [amount_le (h.mono fun _ => And.left),
      amount_le (h.mono fun _ => And.right),
      Tendsto.eventually hg (ge_mem_nhds (lt_add_of_pos_right y zero_lt_one))] with i a b c
    refine ⟨?_,b.trans c⟩
    simpa [amount] using a
  obtain ⟨z,_,lim⟩ := isCompact_Icc.ultrafilter_le_nhds (d.q.ultra.map (J.amount f))
    (le_principal_iff.mpr (show Icc 0 (y+1) ∈ _ from m))
  have hz : J.Mass f z := lim
  rwa [hz.eq]

variable {B}

theorem to_thin (hf : (d.deep B).Mass f x) :
    (d.thin B).Mass (fun t => d.factor t.1 * f t) x := by
  refine Tendsto.congr (fun i => ?_) hf
  dsimp [amount,scale,slot,Stage.thin,Stage.deep]
  rw [← Finset.mul_sum, Probe.beta,mul_comm (Probe.scale i), ← show d.factor i = (d.q.high i).mass from rfl,
    mul_div_mul_left _ _ (d.factor_pos i).ne']

end Mass
end Page

theorem samples_lens :
    ∀ᶠ t in d.samples B, Lens t.2 (-1) (d.q.high t.1) B ((d.deep B).depth t) :=
  (d.eventually_samples B).mpr (d.probe.lens ..)

theorem depth_compare (t : Row) :
    (d.thin B).depth t = d.factor t.1 * (d.deep B).depth t := rfl

variable {d}

theorem Page.depth_pos (J : d.Page) : ∀ᶠ t in J.samples, 0 < J.depth t := by
  cases J with
  | deep B => exact (d.samples_lens B).mono fun _ h => h.pos
  | thin B => exact (d.samples_lens B).mono fun _ h => mul_pos (d.factor_pos _) h.pos

theorem Page.depth_mass (J : d.Page) : J.Mass J.depth J.slot.mass := by
  have hd B : (d.deep B).Mass (d.deep B).depth B.mass :=
    d.probe.depth_mass d.v.horizon B
  cases J with
  | deep B => exact hd _
  | thin B => exact (hd B).to_thin

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
