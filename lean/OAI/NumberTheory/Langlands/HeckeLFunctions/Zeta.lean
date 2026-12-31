module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import OAI.NumberTheory.Langlands.GRH
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.PlacesRational
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The zeta Euler datum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions


open _root_.NumberField InfinitePlace Langlands.NumberField.InfinitePlace
open scoped Classical

/-- Euler data of the Dedekind zeta function, defined via trivial Hecke
character. Its `.L` (when continuable) is our representation of ζ_F. -/
abbrev zeta (F : Type) [Field F] [NumberField F] : EulerData F :=
  (1 : HeckeChar F).euler

variable {F : Type} [Field F] [NumberField F]

namespace zeta

theorem roots (v : FinPlace F) : (zeta F).roots v = {1} := by
  simp [zeta, HeckeChar.euler_roots, LocalChar.roots]

theorem arch (v : InfinitePlace F) :
    (zeta F).arch v = {0} + (if IsComplex v then {1} else 0) := by
  rcases v.isReal_or_isComplex with h | h
  · have hm : v.mult = 1 := mult_isReal ⟨v,h⟩
    simp [zeta, HeckeChar.euler_arch, LocalChar.shifts, LocalChar.shift,
      absDegree_comp, hm, h]
  · have hm : v.mult = 2 := mult_isComplex ⟨v,h⟩
    simp [zeta, HeckeChar.euler_arch, LocalChar.shifts, LocalChar.shift,
      absDegree_comp, hm, h]

variable (F)

theorem shifts :
    (zeta F).shifts = (nrRealPlaces F + nrComplexPlaces F) • ({0} : Multiset ℂ) +
      nrComplexPlaces F • ({1} : Multiset ℂ) := by
  simp only [EulerData.shifts, arch, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, card_eq_nrRealPlaces_add_nrComplexPlaces,
    ← Finset.sum_filter, Finset.sum_const]
  rw [nrComplexPlaces, Fintype.card_subtype]

theorem conductor : (zeta F).conductor = |(discr F : ℝ)| := by
  simp [zeta,HeckeChar.euler_conductor]

theorem growth : (zeta F).HasGrowth 0 where
  card_bdd := ⟨1, by simp [roots]⟩
  norm_le := by simp [roots]

variable {F}

theorem hasProd (h : (zeta F).HasContinuation) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace F ↦ (1 - (v.q : ℂ) ^ (-s))⁻¹) ((zeta F).L s) := by
  simpa [EulerData.localFinite_apply, roots] using
    h.hasProd (growth F) (by rwa [zero_add] : 0+1 < s.re)

variable (F)

/-- Trivial zero correction (subtract one at 0 if separately accounting
for the pole of the completion). -/
def trivialOrder (s : ℂ) : ℕ :=
  (if ∃ n : ℕ, s = -(2 * n) then nrRealPlaces F + nrComplexPlaces F else 0) +
    (if ∃ n : ℕ, s + 1 = -(2 * n) then nrComplexPlaces F else 0)

theorem ord_L (s : ℂ) :
    (zeta F).L.ord s = (zeta F).completed.ord s + trivialOrder F s := by
  rw [EulerData.ord_completed, EulerData.archFactor, shifts, MerUnits.ord_ofShifts]
  have count (p : ℂ → Prop) [DecidablePred p] (z : ℂ) :
      Multiset.countP p {z} = if p z then 1 else 0 := by
    change Multiset.countP p (z ::ₘ 0) = _
    rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]
  simp [trivialOrder, Multiset.countP_add, count]
  split_ifs <;> ring

end zeta

open Filter Topology

/-- Match Mathlib's meromorphic continuation away from the pole. -/
theorem zeta_L_eq (h : (zeta ℚ).HasContinuation) :
    Set.EqOn (zeta ℚ).L riemannZeta {1}ᶜ := by
  refine MerUnits.eqOn_preconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    (fun _ hs ↦ (analyticOn_riemannZeta _ hs).meromorphicNFAt)
    (z := 2) (by norm_num) ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (by norm_num))] with s hs
  apply (zeta.hasProd h hs).unique
  simpa only [FinPlace.q_rat, Function.comp_def, FinPlace.ratEquiv_apply] using
    FinPlace.ratEquiv.hasProd_iff.mpr (riemannZeta_eulerProduct_hasProd hs)

theorem riemannHypothesis_of_grh (h : (zeta ℚ).GRH) : RiemannHypothesis := by
  intro s hs ht h1
  have a := (zeta_L_eq h.continuation)
  have hpos : 0 < (zeta ℚ).L.ord s := by
    apply lt_of_le_of_ne
    · rw [MerUnits.ord_nonneg_iff]
      exact (analyticOn_riemannZeta s h1).congr
        (a.symm.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds h1))
    · rw [Ne, eq_comm, MerUnits.ord_eq_zero_iff, a h1]
      exact not_not.mpr hs
  have h0 : ¬∃ n : ℕ, s = -(2 * n) := by
    rintro ⟨(_|n), rfl⟩
    · norm_num [riemannZeta_zero] at hs
    · exact ht ⟨n, by simp⟩
  rw [zeta.ord_L, zeta.trivialOrder,
    nrComplexPlaces_eq_zero_of_finrank_eq_one (by simp)] at hpos
  exact h.zeros s (by simpa [h0] using hpos)

end OAI.NumberTheory.Langlands.HeckeLFunctions
