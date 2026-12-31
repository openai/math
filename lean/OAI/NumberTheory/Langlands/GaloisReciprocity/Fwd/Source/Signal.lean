module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Feed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Peak
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Growth
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.PNT.Rational

/-!
# Trace signal
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open PNT FRep

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {a b : ℤ} {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}
  {f g : Nat.Primes → ℂ} {U : Set Nat.Primes}

omit [PeriodRings] in
lemma toMean {d} (h : HasPNT primes f d) (hu : U ∈ cofinite) : Mean U f d := by
  classical
  intro a b hab
  have hn : HasPNT primes (U.indicator f) d :=
    h.congr_cofinite (by filter_upwards [hu] with p hp; simp [hp])
  let s (t : ℝ) := Set.Ioo (t + a) (t + b)
  have w (t) : Window (t + a) (t + b) (s t) := Window.Ioo (by gcongr)
  refine ((hn.mass_window a b s w).comp tendsto_intCast_atTop_atTop).congr' ?_
  refine .of_forall fun t ↦ ?_
  have eq : primesIn U a b t = (primes.window (s t)).filter (· ∈ U) := by
    ext
    rw [mem_primesIn, Finset.mem_filter, primes.mem_window (w _).bddAbove, primes_L]
    simp [s, logPrime, and_comm, lt_sub_iff_add_lt', sub_lt_iff_lt_add']
  simp [eq, Size.mass, Finset.sum_filter, weightP, logPrime, Set.indicator]

-- Trace divided also by dimension, up to finitely many terms.
structure Plays (ι : QpBar ℓ ≃+* ℂ) (a : ℤ) (f : Nat.Primes → ℂ) (X : FRep (QpBar ℓ) (AbsGal ℚ)) :
    Prop where
  clear : Clear ι a X
  pos : 0 < X.dim
  relation : ∀ᶠ v : FinPlace ℚ in cofinite, X.dim * f v.p = note ι a X v 1

variable [GeoAPI] [ClearPNT]

namespace Plays

variable (h : Plays ι a f X)

omit [GeoAPI] in
include h in
lemma pnt : ∃ d : ℕ, (a = 0 → d = homDim 1 X) ∧ HasPNT primes f ((d : ℂ) / X.dim) := by
  obtain ⟨d, eq, P⟩ := ClearPNT.law h.clear
  refine ⟨d, eq, HasPrimeLaw.of_rat ?_⟩
  rw [div_eq_inv_mul, ← Complex.ofReal_natCast X.dim, ← Complex.ofReal_inv]
  refine (P.smul (X.dim : ℝ)⁻¹).congr_cofinite ?_
  have : (X.dim : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  filter_upwards [h.relation] with v hv
  simp [← hv, this]

omit [GeoAPI] in
include h in
lemma zero_weight (ha : a = 0) : HasPNT primes f ((homDim 1 X : ℂ) / X.dim) := by
  obtain ⟨d, eq, P⟩ := h.pnt
  rwa [← eq ha]

section
omit [ClearPNT]

lemma one : Plays ι 0 (fun _ ↦ 1) 1 :=
  ⟨Clear.one, by simp, by simp [note]⟩

include h

lemma tensor (k : Plays ι b g Y) : Plays ι (a + b) (fun p ↦ f p * g p) (X.tensor Y) := by
  refine ⟨h.clear.tensor k.clear, by simpa using Nat.mul_pos h.pos k.pos, ?_⟩
  filter_upwards [h.relation, k.relation] with v hf hg
  rw [dim_tensor, Nat.cast_mul, mul_mul_mul_comm, hf, hg]
  rw [note_tensor]

lemma dual : Plays ι (-a) (fun p ↦ conj (f p)) X.dual := by
  refine ⟨h.clear.dual, by simpa using h.pos, ?_⟩
  filter_upwards [h.relation, h.clear.conjugate] with v hf hg
  simp [hg, ← hf]

lemma power (n : ℕ) :
    ∃ Y b, Plays ι b (fun p ↦ f p ^ n) Y ∧ Y.char = X.char ^ n := by
  induction n with
  | zero => exact ⟨1, 0, by simp only [pow_zero]; exact one, by simp⟩
  | succ n ih =>
    obtain ⟨Y, b, k, e⟩ := ih
    exact ⟨Y.tensor X, b + a, by simpa only [pow_succ] using k.tensor h, by simp [pow_succ, e]⟩

end

include h

-- Second moment via dual-tensor.
lemma square : HasPNT primes (fun p ↦ (↑(‖f p‖ ^ 2 : ℝ) : ℂ))
    ((X.homDim X : ℂ) / (X.dim : ℂ) ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simpa [← homDim_eq_invariant, sq]
    using (h.dual.tensor h).zero_weight (neg_add_cancel _)

-- Support at 1 by peak estimate. For this, use also nonnegativity
-- of mixed moments (PNT handles all weights).
lemma law (hu : U ∈ cofinite) (hf : ∀ p, ‖f p‖ ≤ 1) :
    ∃ μ : MeasureTheory.Measure ℂ, MeasureTheory.IsProbabilityMeasure μ ∧ 1 ∈ μ.support ∧
      ∀ a b : ℝ, a < b → ∀ g : ℂ → ℝ, Continuous g →
        Tendsto (fun t ↦ ∑ p ∈ primesIn U a b t, weightP p * g (f p))
          atTop (𝓝 ((b - a) * ∫ x, g x ∂μ)) := by
  obtain ⟨D, fee⟩ := cost X
  have mixed (i j : ℕ) : ∃ d : ℝ, 0 ≤ d ∧
      HasPNT primes (fun p ↦ f p ^ i * conj (f p) ^ j) (d : ℂ) ∧
      (i = j → 1 ≤ (i + 1 : ℝ) ^ D * d) := by
    obtain ⟨Y, _, k, e⟩ := h.power i
    by_cases eq : i = j
    · subst j
      refine ⟨(Y.homDim Y : ℝ) / (Y.dim : ℝ) ^ 2, by positivity, ?_, fun _ ↦ ?_⟩
      · have P := k.square
        simp only [Complex.sq_norm, Complex.normSq_eq_conj_mul_self] at P
        push_cast
        simpa only [map_pow, mul_comm] using P
      · have pos := k.pos
        rw [← mul_div_assoc, one_le_div (by positivity), mul_comm]
        exact_mod_cast fee i Y e k.clear.ss
    obtain ⟨Z, _, l, _⟩ := h.dual.power j
    obtain ⟨d, _, P⟩ := (k.tensor l).pnt
    refine ⟨(d : ℝ) / (Y.tensor Z).dim, by positivity, ?_, fun e ↦ (eq e).elim⟩
    push_cast
    exact P
  refine circle f hf ?_ (fun m n ↦ ?_) ⟨2 + D, fun n ↦ ?_⟩
  · simpa [simple_one.homDim_self] using toMean ((one (ι := ι)).zero_weight rfl) hu
  · obtain ⟨_, _, P, _⟩ := mixed m n
    exact ⟨_, toMean P hu⟩
  · obtain ⟨d, P, big⟩ := peak_power f D mixed n
    exact ⟨_, toMean P hu, big⟩

end Plays

public theorem signal (hc : Clear ι a X) (hs : X.Simple) (hu : U ∈ cofinite)
    {D} (hu' : ∀ v : FinPlace ℚ, v.p ∈ U ↔ v ∉ (D : Set _) ∧ X.Good v)
    (u : Nat.Primes → Fin X.dim → ℂ) (unit : ∀ p i, ‖u p i‖ = 1)
    (rel : ∀ v : FinPlace ℚ, v.p ∈ U → ∀ j : ℤ, ∑ i, u v.p i ^ j = note ι a X v j) :
    ∃ s : Signal, s.good = U ∧ (∀ p j, X.dim * s.rho p j = ∑ i, u p i ^ j) ∧
      s.Valid ∧ s.FiniteSpectrum ∧ Feeds ι a X D s ∧
      HasPNT primes (fun p ↦ ‖s.rho p 1‖ ^ 2) (((X.dim : ℝ) ^ 2)⁻¹) := by
  let r (p) (j : ℤ) := (∑ i, u p i ^ j) / X.dim
  have dn := hs.dim_pos
  have d : (X.dim : ℂ) ≠ 0 := by exact_mod_cast dn.ne'
  have eq (p j) : X.dim * r p j = ∑ i, u p i ^ j := by dsimp [r]; field_simp
  have pows : ∀ v : FinPlace ℚ, v.p ∈ U → ∀ j : ℤ,
      X.dim * r v.p j = note ι a X v j := by simpa [eq] using rel
  have bd (p j) : ‖r p j‖ ≤ 1 := by
    rw [show r p j = _ from rfl, norm_div]
    refine (div_le_one (norm_pos_iff.mpr d)).mpr ((norm_sum_le ..).trans ?_)
    simp [unit]
  have h : Plays ι a (r · 1) X :=
    ⟨hc, dn, by
      have co : ∀ᶠ v : FinPlace ℚ in cofinite, v.p ∈ U :=
        FinPlace.ratEquiv.injective.tendsto_cofinite hu
      filter_upwards [co] with v hv
      simpa using pows v hv 1⟩
  obtain ⟨μ, hμ, supp, lim⟩ := h.law hu (bd · 1)
  refine ⟨⟨U, r, μ⟩, rfl, eq, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun p _ j ↦ ?_, fun p _ ↦ ?_, fun p _ ↦ bd p, hμ, supp,
      fun a b hab f hf _ ↦ lim a b hab f hf⟩
    · have hm (i) : (u p i ^ j)⁻¹ = conj (u p i ^ j) := by
        simp [Complex.inv_def, Complex.normSq_eq_norm_sq, unit]
      change r p (-j) = conj (r p j)
      simp only [r, zpow_neg, hm, map_div₀, map_sum, map_natCast]
    · change r p 0 = 1
      simp [r, d]
  · exact ⟨_, dn.ne', fun p _ ↦ ⟨u p, unit p, fun j ↦ (eq p j).symm⟩⟩
  · exact ⟨hu', pows⟩
  · simpa [hs.homDim_self, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      using h.square.map Complex.reCLM

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source
