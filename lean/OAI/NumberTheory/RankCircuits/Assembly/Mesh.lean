/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.HSpan

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


/-- Dividing [0,d] into n equal arcs. -/
structure Mesh where
  d : ℝ
  n : ℕˢ
  hd : 0 < d
  inf : 1 ≺ (n:ℝˢ)
  test : Testable (HFin n)

attribute [instance] Mesh.test
namespace Mesh

variable (P : Mesh)
abbrev I := HFin P.n

@[internal] def ℓ : ℝˢ := std P.d / (P.n:ℝˢ)

lemma npos : 0 < (P.n:ℝˢ) := by
  have : 0 ≤ (P.n:ℝˢ) := by standardize; positivity
  trop [P.inf]

lemma short : 0 < P.ℓ ∧ P.ℓ ≺ 1 := by
  have := P.hd
  shadow_part ℝˢ at this
  unfold ℓ
  trop [P.npos,P.inf]

@[internal] def left (i : P.I) := (hval i:ℝˢ)*P.ℓ

lemma placement (i : P.I) : 0 ≤ P.left i ∧ P.left i + P.ℓ ≤ std P.d := by
  have pos := P.short.1
  have np := P.npos
  standardize with pos np
  constructor
  · exact mul_nonneg (by positivity) pos.le
  rw [← add_one_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) pos.le).trans
    (mul_div_cancel₀ _ np.ne').le

def place (i : P.I) : ℝ := sts (P.left i)

lemma shadow (i : P.I) : HasSt (P.left i) (P.place i) :=
  has_sts (by trop [P.placement i,P.short])


lemma site (i : P.I) : P.place i ∈ Set.Icc 0 P.d := by
  rw [Set.mem_Icc]
  shadow_part ℝˢ [P.shadow i]
  trop [P.placement i,P.short]

@[internal] def measure : HMeasure P.I :=
  let hl := P.short.1
  ★[l := P.ℓ]((FMeasure.count Finset.univ).density (fun _ => l) (fun _ _ => hl.le))

lemma mass : HMeasure.mass P.measure = std P.d := by
  have hp := P.npos
  standardize with hp
  simpa using mul_div_cancel₀ _ hp.ne'

lemma weigh (f : P.I → ℝˢ) (hf : Legal f) :
    heval P.measure f = hsum (fun i => P.ℓ * f i) := by
  obtain ⟨f,rfl⟩ := hf.internal
  standardize
  simp
  congr 1; ext; simp

open intervalIntegral

@[internal] def avg (f : ℝ → ℝ) (x l : ℝˢ) : ℝˢ := ★((∫ t in x..x+l, f t) / l)

lemma weigh_avg (f : ℝ → ℝ) (hf : Continuous f) :
    heval P.measure (fun i => avg f (P.left i) P.ℓ) = std (∫ t in 0..P.d, f t) := by
  have hp := P.npos
  have hl := P.short.1
  standardize with hp hl
  simp_rw [FMeasure.eval_density, FMeasure.eval_count, mul_div_cancel₀ _ hl.ne']
  rename_i n
  let a (k : ℕ) := (k:ℝ) * (P.d/n)
  have h := sum_integral_adjacent_intervals (μ:=MeasureTheory.volume) (a:=a) (n:=n)
    (fun _ _ => hf.intervalIntegrable ..)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [a,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_mul,one_mul,zero_mul,
    mul_div_cancel₀ _ hp.ne'] using h

lemma avg_st (f : ℝ → ℝ) (hf : Continuous f) {x l : ℝˢ} (hl : 0 < l)
    (hs : l ≺ 1) {a : ℝ} (hx : HasSt x a) :
    HasSt (avg f x l) (f a) := by
  apply tiny_of_le_real
  intro c hc
  change |avg f x l - std (f a)| ≤ std c
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=a)) c hc
  have near (y) (low : x ≤ y) (high : y ≤ x+l) : |y - std a| < std δ := by
    shadow_part ℝˢ at hδ
    trop
  standardize with near hl
  rw [div_sub' hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl]
  have e : l * f a = ∫ _t : ℝ in x..x+l, f a := by simp
  rw [e, ← integral_sub (hf.intervalIntegrable ..) intervalIntegrable_const, ← norm_eq_abs]
  simpa [abs_of_pos hl] using
    (norm_integral_le_of_norm_le_const (a:=x) (b:=x+l) (f:=fun t => f t - f a) (C:=c)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        exact (h (near y hy.1.le hy.2)).le))

open HSpan

lemma finite : HMeasure.mass P.measure ≼ 1 := by rw [P.mass]; trop

def span : Span P.I := (exists_extends P.measure P.finite).choose

lemma extends_span : Extends P.measure P.span := (exists_extends _ P.finite).choose_spec

lemma position (f : ℝ → ℝ) (hf : Continuous f) :
    P.span.eval (f ∘ P.place) = ∫ t in 0..P.d, f t := by
  have e := P.extends_span.eq (f ∘ P.place) (fun i => avg f (P.left i) P.ℓ)
    (by legal) (fun i => avg_st f hf P.short.1 P.short.2 (P.shadow i))
  rw [P.weigh_avg f hf] at e
  exact e.unique (HasSt.of_std _)

lemma riemann (f : ℝ → ℝ) (hf : Continuous f) (g : P.I → ℝˢ) (hg : Legal g)
    (h : ∀ i, HasSt (g i) (f (P.place i))) :
    HasSt (heval P.measure g) (∫ t in 0..P.d, f t) := by
  rw [← P.position f hf]
  exact P.extends_span.eq _ g hg h
