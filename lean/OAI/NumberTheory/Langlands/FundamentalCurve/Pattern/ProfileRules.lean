module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Operations

/-!
# Profile envelopes are cofinal

Application of the patching construction to profiles. Here we assume
basic smooth cylindrical function properties parametrically.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open TimeGroup Set Filter Topology
open scoped NNReal

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Basic properties of smooth cylindrical functions. -/
class CylRules (K : Type*) [Group K] [TopologicalSpace K] : Prop where
  continuous {f : TimeGroup K → ℝ} : CylSmooth f → Continuous f
  const (r : ℝ) : CylSmooth (fun _ : TimeGroup K => r)
  add {f g : TimeGroup K → ℝ} : CylSmooth f → CylSmooth g → CylSmooth (f + g)
  sub {f g : TimeGroup K → ℝ} : CylSmooth f → CylSmooth g → CylSmooth (f - g)
  mul {f g : TimeGroup K → ℝ} : CylSmooth f → CylSmooth g → CylSmooth (f * g)
  shift {f : TimeGroup K → ℝ} (x y : TimeGroup K) : CylSmooth f →
    CylSmooth (fun z => scale x * f (x * z / y))
  flip {f : TimeGroup K → ℝ} : CylSmooth f →
    CylSmooth (fun z => scale z⁻¹ * f z⁻¹)
  bump (x : TimeGroup K) {s} : s ∈ 𝓝 x →
    ∃ u : TimeGroup K → ℝ, CylTest u ∧
      tsupport u ⊆ s ∧ (∀ y, u y ∈ Icc (0 : ℝ) 1) ∧ ∀ᶠ y in 𝓝 x, u y = 1

variable [CylRules K] {a b : Pattern (TimeGroup K)}

theorem canBlend_cyl :
    CanBlend (CylSmooth : (TimeGroup K → ℝ) → Prop) where
  zero := CylRules.const _
  mix v hu hf := CylRules.add (CylRules.mul hu (CylRules.const v))
    (CylRules.mul (CylRules.sub (CylRules.const 1) hu) hf)
  bump x _ hs := by
    obtain ⟨u, h, k⟩ := CylRules.bump x hs
    exact ⟨u, h.cylSmooth, CylRules.continuous h.cylSmooth, h.hasCompactSupport, k⟩

theorem Envelope.profile_between (h : a.Envelope b) :
    ∃ F, F.IsProfile ∧ a.Envelope F ∧ F.Envelope b := by
  obtain ⟨F, e, q, k⟩ := canBlend_cyl.exists_between h
  exact ⟨F, ⟨e.cutoff, q⟩, e, k⟩

theorem Envelope.profile_between_nonzero [T2Space K] (h : a.Envelope b) (hb : b ≠ 0) :
    ∃ F, F.IsProfile ∧ F ≠ 0 ∧ a.Envelope F ∧ F.Envelope b := by
  by_cases ha : a = 0
  · obtain ⟨x, hx⟩ := h.cutoff.exists_pos hb
    have ex : (single x 0).Envelope b := by
      refine ⟨h.cutoff, ?_⟩
      rintro y (rfl : y = x)
      simpa
    obtain ⟨F, p, e, k⟩ := ex.profile_between
    subst a
    exact ⟨F, p, e.ne_zero (single_ne_zero _ _), e.of_le (zero_le _), k⟩
  · obtain ⟨F, p, e, k⟩ := h.profile_between
    exact ⟨F, p, e.ne_zero ha, e, k⟩

theorem exists_tightens_profile [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    (a : Pattern (TimeGroup K)) : ∃ F, a.Tightens F ∧ ∀ n, (F n).IsProfile := by
  obtain ⟨F, h, q⟩ := canBlend_cyl.exists_tightens a
  exact ⟨F, h, fun n => ⟨(h.envelope n).cutoff, q n⟩⟩

@[simp]
theorem isProfile_zero : IsProfile (0 : Pattern (TimeGroup K)) :=
  ⟨isCutoff_zero, CylRules.const _⟩

theorem IsProfile.add (h : a.IsProfile) (k : b.IsProfile) : (a + b).IsProfile :=
  ⟨h.cutoff.add k.cutoff, CylRules.add h.smooth k.smooth⟩

theorem IsProfile.smul (h : a.IsProfile) {r : ℝ≥0} (hr : 0 < r) : (r • a).IsProfile :=
  ⟨h.cutoff.smul hr, CylRules.mul (CylRules.const (r : ℝ)) h.smooth⟩

variable [IsTopologicalGroup K]

theorem IsProfile.shift (h : a.IsProfile) (x y) : (a.shift x y).IsProfile :=
  ⟨h.cutoff.shift x y, CylRules.shift x y h.smooth⟩

theorem IsProfile.flip (h : a.IsProfile) : a.flip.IsProfile :=
  ⟨h.cutoff.flip, CylRules.flip h.smooth⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
