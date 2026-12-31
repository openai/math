module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops
public import OAI.NumberTheory.Langlands.ProductAPI
import OAI.NumberTheory.Langlands.UCusp.Operations
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Testing an isobar against a cuspidal via Rankin–Selberg
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PairTest
open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]

/-- Analytic profile with pole multiplicities `m c` at endpoints shifted by `-ic`. -/
structure Profile (D : EulerData F) (ε : ℂˣ) (m : ℝ → ℕ) : Prop where
  tempered : D.Tempered
  cont : D.HasContinuation
  fe : D.HasFE ε
  rh (s : ℂ) : 0 < D.completedCentered.ord s → s.re = 1 / 2
  poles (s : ℂ) : D.completedCentered.ord s < 0 → s.re = 0 ∨ s.re = 1
  order (s : ℂ) : s.re = 0 ∨ s.re = 1 →
    D.completedCentered.ord s = -(m (-s.im) : ℤ)

namespace Profile

open EulerData

private theorem unit : Profile (1 : EulerData F) 1 (fun _ => 0) := by
  refine ⟨tempered_one, hasContinuation_one, hasFE_one, ?_, ?_, ?_⟩ <;> simp

private theorem mult {D E : EulerData F} {ε ε' : ℂˣ} {m m' : ℝ → ℕ}
    (h : Profile D ε m) (g : Profile E ε' m') :
    Profile (D * E) (ε * ε') (fun c => m c + m' c) where
  tempered := h.tempered.mul g.tempered
  cont := h.cont.mul g.cont
  fe := h.fe.mul g.fe h.cont g.cont
  rh s := by
    rw [h.cont.completedCentered_mul g.cont, MerUnits.ord_mul]
    exact fun p => Or.elim (by omega) (h.rh s) (g.rh s)
  poles s := by
    rw [h.cont.completedCentered_mul g.cont, MerUnits.ord_mul]
    exact fun p => Or.elim (by omega) (h.poles s) (g.poles s)
  order s r := by
    rw [h.cont.completedCentered_mul g.cont, MerUnits.ord_mul, h.order s r, g.order s r]
    omega

end Profile

variable {r n : ℕ} [NeZero r] [NeZero n]

private theorem exceptional (π : UCusp F r) (τ : UCusp F n) (c : ℝ) :
    RS.Exceptional π τ.dual c ↔ TotalCusp.of π = .of (τ.shift c) := by
  rw [RS.Exceptional, UCusp.dual_dual]
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    obtain rfl : n = r := congrArg TotalCusp.rank h.symm
    exact ⟨rfl, (TotalCusp.of_inj ..).mp h⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K] {e : ClosureHom ℚ F}

variable (rs : RS.ProductTheorem F) (hz : Ze K e)
include rs hz

private theorem cusp (π : UCusp F r) (τ : UCusp F n) :
    Profile (π.pair τ.dual) (π.pairRootNumber τ.dual)
      (fun c => (Isobar.of π).mult (.of (τ.shift c))) := by
  classical
  let := rs.main
  have fe := RS.Theorem.completion π τ.dual
  have p := RS.Theorem.poles π τ.dual
  have rh := (hz.cusp π τ.dual).rh
  have criterion (s : ℂ) (pole : (π.pair τ.dual).completedCentered.ord s < 0) :
      (s.re = 0 ∨ s.re = 1) ∧ RS.Exceptional π τ.dual (-s.im) := by
    obtain ⟨c, h⟩ : ∃ c, RS.Exceptional π τ.dual c := by
      by_contra hh
      exact (p.regular hh s).not_gt pole
    have loc := p.exceptional c h s
    dsimp only at loc
    split at loc
    · rename_i h'
      rcases h' with rfl|rfl <;> simpa using h
    · exact (loc.not_gt pole).elim
  refine ⟨(rs.product π τ.dual).pair.tempered, fe.continuation, fe.fe, rh,
    fun s h => (criterion s h).1, ?_⟩
  intro s hs
  rw [Isobar.of, Isobar.mult_singleton]
  split
  · rename_i h
    have z := p.exceptional _ ((exceptional ..).mpr h) s
    dsimp only at z
    rw [ite_eq_left] at z
    · exact z
    · rcases hs with h|h
      · left; apply Complex.ext <;> simp [h]
      · right; apply Complex.ext <;> simp [h]
  · rename_i h
    rw [Nat.cast_zero, neg_zero]
    apply le_antisymm
    · by_contra! pos
      rcases hs with h'|h' <;> linarith [rh s pos]
    · by_contra! neg
      exact h ((exceptional ..).mp (criterion s neg).2)

omit rs hz in
theorem cons (p : TotalCusp F) (I : Isobar F) (τ : UCusp F n) :
    Isobar.pair (p ::ₘ I) (.of τ) = p.cusp.pair τ * I.pair (.of τ) := by
  simp [Isobar.pair, Isobar.of]; rfl

theorem paired (I : Isobar F) (τ : UCusp F n) :
    Profile (I.pair (.of τ.dual)) (I.pairRootNumber (.of τ.dual))
      (fun c => I.mult (.of (τ.shift c))) := by
  induction I using Multiset.induction with
  | empty => simpa [Isobar.pair, Isobar.pairRootNumber] using Profile.unit
  | cons p I ih =>
    have eps : Isobar.pairRootNumber (p ::ₘ I) (.of τ.dual) =
        p.cusp.pairRootNumber τ.dual * Isobar.pairRootNumber I (.of τ.dual) := by
      simp [Isobar.pairRootNumber, Isobar.of]; rfl
    rw [cons, eps, ← Multiset.singleton_add]
    simp only [Isobar.mult_add]
    exact (cusp rs hz p.cusp τ).mult ih

end OAI.NumberTheory.Langlands.GaloisReciprocity.PairTest
