module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Bridge
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.CliffordMultiplicity

/-!
# The symmetric moment estimates (Z:symmetric)

Given purity and simplicity of the symmetric powers (even on restriction to an
open subgroup), twisting by finite characters preserves these properties. Apply
the twisted prime law. For the moment estimate use analytic continuation at 1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open Filter PNT

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {ι : QpBar p ≃+* ℂ} {D : FRep (QpBar p) (AbsGal F)} [PeriodRings]

variable (ι D) in
structure PowerData : Prop where
  good : ∀ᶠ v in cofinite, D.Good v
  simple (n : ℕ) : (D.sym n).Simple
  strong (n : ℕ) (H : Subgroup (AbsGal F)) (h : IsOpen (H : Set (AbsGal F))) :
    ((D.sym n).comp H.subtype).Simple
  dim (n : ℕ) : (D.sym n).dim = n+1
  geometric (n : ℕ) : (D.sym n).Geometric
  weight (n : ℕ) : (D.sym n).HasWeight ι (-n)
  real (n : ℕ) (v) (hv : D.Good v) : (U n (x ι D v)).im = 0
  trace (n : ℕ) (v) (hv : D.Good v) :
    U n (x ι D v) =
      ((v.q : ℝ) ^ (-(n : ℝ) / 2)) • ι ((D.sym n).aFrobTrace v)

-- Input lemmas.
class FiniteInputs [PeriodRings] : Prop where
  geometric {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {W : FRep (QpBar p) (AbsGal F)} : W.OpenKer → W.Geometric
  span {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Γ : Type} [Group Γ] [Fintype Γ] (c : Γ → k) (hc : ∀ a b, IsConj a b → c a = c b) :
    c ∈ Submodule.span k {χ | ∃ W : FRep k Γ, W.Simple ∧ χ = W.char}
  sum {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Γ : Type} [Group Γ] [Fintype Γ]
      (W : FRep k Γ) (hs : W.Simple) (h : W.char ≠ 1) : ∑ g, W.char g = 0

variable [GeoAPI] [BlockPurity] [FrequencyAssumption]

section

variable [FiniteInputs] {Γ : Type} [Group Γ] [Fintype Γ]

private theorem PowerData.twisted_simple (h : PowerData ι D)
    (f : AbsGal F →* Γ) (hf : Function.Surjective f) (ho : IsOpen (f.ker : Set (AbsGal F)))
    (W : FRep (QpBar p) Γ) (hs : W.Simple) (n : ℕ) :
    GradedLaw .poly (ideals F)
      (fun v => ι (W.char (f v.aFrob)) * U n (x ι D v))
      (if n = 0 then (∑ g, ι (W.char g)) / Fintype.card Γ else 0) := by
  let := polyInput
  have hk : (W.comp f).OpenKer := by
    rw [FRep.openKer_iff_eventually]
    filter_upwards [ho.mem_nhds (f.ker.one_mem)] with g (hg : f g = 1)
    change W.ρ (f g) = 1
    rw [hg, map_one]
  have hg := FiniteInputs.geometric hk
  have hw : (W.comp f).HasWeight ι 0 := by
    apply FRep.hasWeight_of_finite
    simpa using hk.finite_image isCompact_univ
  by_cases hn : n = 0
  · subst n
    by_cases he : W.char = 1
    · have hc : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [he, hc]
      exact twisted_one ι .poly
    rw [ite_eq_left rfl, ← map_sum, FiniteInputs.sum _ hs he, map_zero, zero_div]
    refine (twisted_no_tate ι .poly 0 (hs.comp_of_surjective hf) hg
      (by simpa using hw) ?_).congr ?_
    · rw [Int.zero_ediv, FRep.tateLine_zero]
      intro _ e
      apply he
      funext g
      obtain ⟨g, rfl⟩ := hf g
      simpa using congrFun e.char g
    · filter_upwards with v
      simp [FRep.aFrobTrace]
  have hs' : ((W.comp f).tensor (D.sym n)).Simple := by
    have hsurj : Function.Surjective (QuotientGroup.kerLift f) := by
      intro g
      obtain ⟨g, rfl⟩ := hf g
      exact ⟨QuotientGroup.mk' _ g, rfl⟩
    exact (hs.comp_of_surjective hsurj).tensor_comp_mk (h.strong n f.ker ho)
  rw [ite_eq_right hn]
  refine (twisted_no_tate ι .poly n hs' (hg.tensor (h.geometric n))
    (by simpa using hw.tensor (h.weight n)) ?_).congr ?_
  · intro _ e
    have he : W.dim * (n+1) = 1 := by simpa [h.dim] using e.dim
    have : n+1 ∣ 1 := (dvd_mul_left _ _).trans (dvd_of_eq he)
    rw [Nat.dvd_one] at this
    omega
  · filter_upwards [h.good] with v hv
    rw [h.trace n v hv]
    simp [FRep.aFrobTrace, mul_left_comm]

private theorem PowerData.twisted (h : PowerData ι D)
    (f : AbsGal F →* Γ) (hf : Function.Surjective f) (ho : IsOpen (f.ker : Set (AbsGal F)))
    (c : Γ → ℂ) (hc : ∀ a b, IsConj a b → c a = c b) (n : ℕ) :
    GradedLaw .poly (ideals F)
      (fun v => c (f v.aFrob) * U n (x ι D v))
      (if n = 0 then (∑ g, c g) / Fintype.card Γ else 0) := by
  obtain ⟨c, rfl⟩ : ∃ c' : Γ → QpBar p, c = fun g => ι (c' g) :=
    ⟨fun g => ι.symm (c g), funext fun g => (ι.apply_symm_apply _).symm⟩
  have hm := FiniteInputs.span c (fun a b h => ι.injective (hc a b h))
  clear hc
  dsimp only
  induction hm using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨W, hs, rfl⟩ := hc
    exact h.twisted_simple f hf ho W hs n
  | zero =>
    simp
    exact GradedLaw.zero _ _
  | add c c' _ _ h h' =>
    convert! h.add h' using 1
    · ext v
      simp [add_mul]
    · simp [Finset.sum_add_distrib, add_div]
      split <;> simp
  | smul a c _ h =>
    convert! h.smul (ι a) using 1
    · ext v
      simp [mul_assoc]
    · split <;> simp [← Finset.mul_sum, mul_div_assoc]

theorem PowerData.dyadic (h : PowerData ι D) (s : Set (FinPlace F)) (hs : s ∈ cofinite) :
    Dyadic ι D s := by
  intro Γ _ _ f hf ho c hc n
  obtain ⟨C, A, hC, bound⟩ := Frequency.Law.dyadic ((h.twisted f hf ho c hc n).congr (v := s.indicator _) (by
    filter_upwards [hs] with v hv
    rw [Set.indicator_of_mem hv]))
  exact ⟨C, A, hC, fun X hX t => bound t X hX⟩

end

private theorem PowerData.logLaw (h : PowerData ι D) (n : ℕ) :
    LogLaw (fun v => (U n (x ι D v)).re) (if n = 0 then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    have hw : (1 : FRep (QpBar p) (AbsGal F)).HasWeight ι (-0) := by
      rw [neg_zero]
      exact FRep.hasWeight_one
    simpa [tateMult_one, FRep.aFrobTrace] using
      (trace_estimates FRep.simple_one FRep.geometric_one hw).2
  have ht : (D.sym n).tateMult n = 0 := tateMult_zero (h.simple n) _ (by
    intro _ e
    have : n+1 = 1 := by simpa [h.dim] using e.dim
    omega)
  rw [ite_eq_right hn, ← Nat.cast_zero, ← ht]
  refine (trace_estimates (h.simple n) (h.geometric n) (h.weight n)).2.congr ?_
  filter_upwards [h.good] with v hv
  rw [h.trace n v hv, Int.cast_natCast]

private theorem PowerData.product (h : PowerData ι D) (i j : ℕ) :
    LogLaw (fun v => (U i (x ι D v) * U j (x ι D v)).re) (if i = j then 1 else 0) := by
  simp_rw [U_mul, Complex.re_sum]
  convert! LogLaw.sum (s := Finset.range (min i j + 1))
    (fun a _ => h.logLaw (i+j-2*a)) using 1
  rw [Finset.sum_eq_single_of_mem (min i j) (by simp)]
  · congr 1
    exact propext (by omega)
  · intro a ha hne
    rw [Finset.mem_range] at ha
    exact ite_eq_right (by omega)

private theorem PowerData.square (h : PowerData ι D) (t : Finset ℕ) (b : ℕ → ℝ) :
    LogLaw (fun v => ((∑ n ∈ t, b n • U n (x ι D v)) ^ 2).re)
      (∑ n ∈ t, b n ^ 2) := by
  convert! LogLaw.sum (s := t) (fun i _ => LogLaw.sum (s := t) fun j _ =>
    (h.product i j).smul (b i * b j)) using 1
  · funext v
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
    simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [sq]
    · intro j _ hne
      simp [Ne.symm hne]

theorem PowerData.moment (h : PowerData ι D) (s : Set (FinPlace F)) (hs : s ∈ cofinite) :
    Moment ι D s := by
  intro t b P
  refine (h.square t b).congr (u := s.indicator (fun v => ‖P (x ι D v)‖ ^ 2)) ?_
  filter_upwards [hs, h.good] with v hv hgood
  have hi : (P (x ι D v)).im = 0 := by
    simp [P, Complex.im_sum, fun n => h.real n v hgood]
  rw [Set.indicator_of_mem hv]
  change (P (x ι D v)^2).re = _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [hi, sq]

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
