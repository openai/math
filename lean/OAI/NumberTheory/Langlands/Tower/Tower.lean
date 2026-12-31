module

public import OAI.NumberTheory.Langlands.JensenTest.AC
public import OAI.NumberTheory.Langlands.Tower.Jensen
import OAI.NumberTheory.Langlands.Mean.Tight

/-! Tower Jensen supplies the scalar analytic criterion. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tower

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)}
  (T : Tower (Cp p) S) (x : T.X) (U : Set T.X)

/-- Sample evaluation: center, terminals, outer. -/
def samples : Unit ⊕ U ⊕ T.X → T.X :=
  Sum.elim (fun _ => x) (Sum.elim Subtype.val id)

@[fun_prop]
lemma continuous_samples : Continuous (T.samples x U) := by
  unfold samples
  fun_prop

noncomputable def sampleAlgebra : Subalgebra (Cp p) (Unit ⊕ U ⊕ T.X → Cp p) :=
  T.R.map {
    toFun := fun f => f ∘ T.samples x U
    map_one' := rfl
    map_zero' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

lemma mem_sampleAlgebra (f : Unit ⊕ U ⊕ T.X → Cp p) :
    f ∈ T.sampleAlgebra x U ↔ ∃ g ∈ T.R, g ∘ T.samples x U = f := Iff.rfl

variable {T x U} {η : ℝ} {ν : Mean U} {μ : Mean T.X}

lemma IsJensen.ac (h : T.IsJensen x U η ν μ)
    (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hU : IsCompact U) (ht : μ.Tight) :
    (JensenTest.three hη ν μ).AC (T.sampleAlgebra x U) where
  tight := by
    have : CompactSpace U := isCompact_iff_compactSpace.mp hU
    exact (ht.map (by fun_prop)).mix ((ν.tight_of_compactSpace).map (by fun_prop)) ⟨hη.1.le,hη.2⟩
  lc := by
    rintro f ⟨a,b,hf⟩ s
    rw [isOpen_sum_iff, isOpen_sum_iff, funext hf]
    exact ⟨(IsLocallyConstant.const (a + b * η)) s,
      (IsLocallyConstant.const (a + b * 1)) s,
      (IsLocallyConstant.const (a + b * 0)) s⟩
  bounded := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := (T.mem_sampleAlgebra ..).mp hf
    obtain ⟨M,hM⟩ := T.bdd hg
    exact (HasBound.of_norm_le hM).comp _
  continuous := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := (T.mem_sampleAlgebra ..).mp hf
    exact (T.uc hg).continuous.comp (T.continuous_samples x U)
  log_mean := by
    intro f hf d hd hle
    obtain ⟨g,hg,rfl⟩ := (T.mem_sampleAlgebra ..).mp hf
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hl := Real.log_pos hp
    let c := -(Real.log p)⁻¹
    have he (z : Cp p) (r : ℝ) : ‖z‖ ≤ Real.exp r ↔ Deep p z (c * r) := by
      rw [Deep, pRad, Real.rpow_def_of_pos (by linarith : 0 < (p : ℝ))]
      rw [show Real.log p * -(c * r) = r by unfold c; field_simp]
    rw [he, ← Mean.const_mul, JensenTest.three_source, add_comm]
    refine h _ hg
      (((HasBound.const c).mul hd).comp (fun u => .inr (.inl u)))
      (((HasBound.const c).mul hd).comp (fun y => .inr (.inr y)))
      (fun u => (he _ _).mp (hle (.inr (.inl u)))) (fun y => (he _ _).mp (hle (.inr (.inr y))))

end OAI.NumberTheory.Langlands.Tower
