module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Principal
public import OAI.NumberTheory.RankCircuits.XL.Auto.Rational

/-!
# Congruence subgroups at rational level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Rational Gamma. As usual restrict to N nonzero when comparing with
mathlib's principal congruence subgroup. -/
def GammaQ (N : ℕ) : Subgroup QG :=
  (Level.full N).ga.comap irat

lemma mem_GammaQ (N : ℕ) (x : QG) :
    x ∈ GammaQ N ↔ irat x ∈ (Level.full N).ga := Iff.rfl

lemma GammaQ_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) : GammaQ N ≤ GammaQ M :=
  Subgroup.comap_mono (Level.ga_mono (Level.full_anti hN h))

lemma Level.exists_sgQ {L : Level} {x : QG} (h : irat x ∈ L.ga) :
    ∃ γ, sgQ γ = x := by
  obtain ⟨_,_,e⟩ := h
  exact (irat_mem_range_ig _).mp ⟨_,e⟩

lemma GammaQ.exists_sgQ {N : ℕ} {x : QG} (h : x ∈ GammaQ N) :
    ∃ γ, sgQ γ = x :=
  Level.exists_sgQ ((mem_GammaQ ..).mp h)

lemma sgQ_mem_GammaQ (N : ℕ) [NeZero N] (γ : SG) :
    sgQ γ ∈ GammaQ N ↔ sg (ZMod N) γ = 1 := by
  rw [mem_GammaQ, irat_sgQ, Level.ig_mem_ga, Level.mem_full, res_sgK]


lemma Level.full_conj (N : ℕ) (k : KA) {x : GA}
    (h : x ∈ (Level.full N).ga) :
    ig k * x * (ig k)⁻¹ ∈ (Level.full N).ga := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [← map_inv, ← map_mul, ← map_mul, Level.ig_mem_ga]
  exact Subgroup.Normal.conj_mem inferInstance u hu k

lemma mem_GammaQ_iff_conj (N : ℕ) (k : KA) (x : QG) :
    x ∈ GammaQ N ↔ (ig k)⁻¹ * irat x * ig k ∈ (Level.full N).ga := by
  rw [mem_GammaQ]
  constructor
  · intro h
    simpa using Level.full_conj N k⁻¹ h
  · intro h
    simpa [mul_assoc] using Level.full_conj N k h

lemma GammaQ.conj_sgQ (γ : SG) {x : QG} {N : ℕ} (h : x ∈ GammaQ N) :
    sgQ γ * x * (sgQ γ)⁻¹ ∈ GammaQ N := by
  rw [mem_GammaQ, map_mul, map_mul, map_inv, irat_sgQ]
  exact Level.full_conj _ _ h

lemma exists_GammaQ {P : GA → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ N, N ≠ 0 ∧ ∀ x ∈ GammaQ N, P (irat x) := by
  obtain ⟨N,hN,e⟩ := Level.full_basis_ga.mem_iff.mp h
  exact ⟨N,hN,fun _ hx => e hx⟩

/-- Neighborhoods for the congruence topology at the identity matrix. -/
def congrFilter : Filter QG :=
  Filter.comap irat (𝓝 1)

lemma congrFilter_basis :
    congrFilter.HasBasis (fun N => N ≠ 0) (fun N => (GammaQ N : Set QG)) :=
  Level.full_basis_ga.comap irat

lemma congrFilter_iff {P : QG → Prop} :
    (∀ᶠ x in congrFilter, P x) ↔ ∃ N, N ≠ 0 ∧ ∀ x ∈ GammaQ N, P x := by
  rw [congrFilter_basis.eventually_iff]
  rfl

lemma tendsto_irat : Tendsto irat congrFilter (𝓝 1) :=
  tendsto_comap

lemma eventually_GammaQ (N : ℕ) : ∀ᶠ x in congrFilter, x ∈ GammaQ N :=
  tendsto_irat.eventually ((Level.good_full N).isOpen_ga.mem_nhds (Subgroup.one_mem _))

lemma tendsto_conj_congr (x : QG) :
    Tendsto (fun y => x * y * x⁻¹) congrFilter congrFilter := by
  apply tendsto_comap_iff.mpr
  simp only [Function.comp_def, map_mul, map_inv]
  simpa using (tendsto_irat.const_mul (irat x)).mul_const (irat x)⁻¹

lemma GammaQ.exists_conj (x : QG) (N : ℕ) :
    ∃ M, M ≠ 0 ∧ ∀ y ∈ GammaQ M, x * y * x⁻¹ ∈ GammaQ N :=
  congrFilter_iff.mp ((tendsto_conj_congr x).eventually (eventually_GammaQ N))

end OAI.NumberTheory.RankCircuits.XL.Auto
