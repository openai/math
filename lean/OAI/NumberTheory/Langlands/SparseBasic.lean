module

public import OAI.NumberTheory.Langlands.FRep.Sparse
public import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Sparse hypotheses

Constructors from bounds away from small sets, including the cofinite case.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Asymptotics

variable {F : Type} [Field F] [NumberField F]
variable {S : Set (FinPlace F)} {u : ℕ → ℝ}

lemma natCast_sample_gap : (fun j : ℕ => ((j+1 : ℕ) : ℝ)) =o[atTop] (fun j => (j : ℝ) ^ 2) := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/c)),
    eventually_ge_atTop 1] with j hj hj'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Nat.cast_add,
    Nat.cast_one]
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj'
  nlinarith [(div_le_iff₀ hc).mp hj]

lemma isLittleO_log_const (m : ℕ) :
    (fun _ => Real.log m) =o[cofinite ⊓ 𝓟 S] (fun v => Real.log v.q) :=
  isLittleO_const_left.mpr (.inr (tendsto_atTop_mono (fun _ => le_abs_self _) (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (FinPlace.tendsto_q_cofinite.mono_left inf_le_left)))))

namespace FRep

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X X' : FRep (QpBar p) (AbsGal F)} {Y Y' : FRep (QpBar p') (AbsGal F)}
variable {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

lemma SparseSameTrace.of_eventually (hs : SampleSet S u)
    (h : ∀ᶠ v in cofinite ⊓ 𝓟 S, ∃ t, X.aFrobTrace v = ι t ∧ Y.aFrobTrace v = ι' t) :
    X.SparseSameTrace ι Y ι' :=
  let ⟨_, _, hs', h'⟩ := hs.shrink h
  ⟨_, _, hs', h'⟩

lemma SameTrace.sparse (h : X.SameTrace ι Y ι') : X.SparseSameTrace ι Y ι' :=
  let ⟨_, hs, h'⟩ := SampleSet.exists_of_degreeOne tendsto_natCast_atTop_atTop h
  ⟨_, _, hs, h'⟩

lemma SparseSameTrace.tensor (h : X.SparseSameTrace ι Y ι') (h' : X'.SameTrace ι Y' ι') :
    (X.tensor X').SparseSameTrace ι (Y.tensor Y') ι' := by
  obtain ⟨_, _, hs, h⟩ := h
  exact ⟨_, _, hs.inter_degreeOne h', fun v hv =>
    let ⟨t, h₁, h₂⟩ := h v hv.1
    let ⟨t', h₁', h₂'⟩ := hv.2
    ⟨t * t', by rw [map_mul, ← h₁, ← h₁']; simp [aFrobTrace],
      by rw [map_mul, ← h₂, ← h₂']; simp [aFrobTrace]⟩⟩

lemma SparseSameTrace.congr (h : X.SparseSameTrace ι Y ι') (e : X.Iso X') (e' : Y.Iso Y') :
    X'.SparseSameTrace ι Y' ι' := by
  simpa only [SparseSameTrace, aFrobTrace, e.char, e'.char] using h

lemma SparseArithmeticBound.of_eventually
    (hE : FiniteDimensional ℚ E) (hβ : 0 ≤ β) (hs : SampleSet S u) (hu : Monotone u)
    (hg : (fun j => u (j + 1)) =o[atTop] (fun j => u j ^ 2))
    (m : FinPlace F → ℕ)
    (hm : (fun v => Real.log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => Real.log v.q))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ v in cofinite ⊓ 𝓟 S, 0 < m v ∧
      ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m v * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)) :
    X.SparseArithmeticBound ι E β :=
  let ⟨_, sub, hs', h'⟩ := hs.shrink h
  ⟨hE, hβ, _, _, hs', hu, hg, m, hm.mono (inf_le_inf_left _ (principal_mono.mpr sub)), C, hC, h'⟩

lemma ArithmeticBound.sparse (h : X.ArithmeticBound ι E β) : X.SparseArithmeticBound ι E β :=
  let ⟨m, hm, C, hC, hb⟩ := h.bound
  let ⟨_, hs, hb⟩ := SampleSet.exists_of_degreeOne tendsto_natCast_atTop_atTop hb
  ⟨h.finite, h.nonneg, _, _, hs, Nat.mono_cast, natCast_sample_gap, fun _ => m,
    isLittleO_log_const m, C, hC, fun v hv => ⟨hm, hb v hv⟩⟩

end FRep

end OAI.NumberTheory.Langlands
