module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Bundle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Account
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rating
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Steps
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Payout on a rated bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open _root_.MeasureTheory Down Spindle ED
open scoped Ac

variable {G : Ac} [Abel G] [Measured G] {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}
  {F : Cloth S A} [F.Still]
variable {Ω : Type} [MeasurableSpace Ω] {Λ : Type}

variable [Fintype Λ]

set_option backward.isDefEq.respectTransparency.types false in
omit [Division] in
private lemma split {μ : Measure Ω} {l : Ω → Λ} (hl : ∀ j, MeasurableSet (bin l j))
    (n : Λ → ℕ) (f : Λ → Ω → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    ∑ j, n j • (∫ x in bin l j, f j x ∂μ) = ∫ x, n (l x) * f (l x) x ∂μ := by
  classical
  simp_rw [nsmul_eq_mul, ← integral_const_mul,
    ← integral_indicator (hl _)]
  rw [← integral_finsetSum _ (fun j _ ↦ ((hf j).const_mul _).indicator (hl j))]
  congr 1; funext x
  simp [Set.indicator, bin]

variable (m : Meter F.Pool Ω)

def payout (n : Ω → ℕ) (f : Ω → ℝ) (u : ℝ) : Bill :=
  (∫ x, (n x : ℝ) ∂m.measure, ∫ x, n x * f x ∂m.measure,
   ∫ x, n x * max (f x - u) 0 ∂m.measure)

private def small (E : Set Ω) (f : Ω → ℝ) (u : ℝ) : Bill :=
  (∫ _ in E, (1:ℝ) ∂m.measure, ∫ x in E, f x ∂m.measure,
   ∫ x in E, max (f x - u) 0 ∂m.measure)

private lemma chunks {l : Ω → Λ} (hl : ∀ j, MeasurableSet (bin l j))
    (n : Λ → ℕ) (f : Λ → Ω → ℝ) (hf : ∀ j, Integrable (f j) m.measure) (u : ℝ) :
    ∑ j, n j • small m (bin l j) (f j) u = payout m (n ∘ l) (fun x ↦ f (l x) x) u := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum]
    simpa only [mul_one] using! split (μ := m.measure) hl n (fun _ _ ↦ 1) (fun _ ↦ integrable_const _)
  · rw [Prod.snd_sum,Prod.fst_sum]
    exact split hl n f hf
  · rw [Prod.snd_sum,Prod.snd_sum]
    exact split hl n (fun j x ↦ max (f j x - u) 0)
      (fun j ↦ ((hf j).sub (integrable_const u)).sup (integrable_const _))

private lemma bill_cell {t : Toll G} (k : J) (W : Width d) {f : Ω → ℝ}
    (r : Rated m.measure (fun E ↦ m.cell E W) ((twist S t).d k (F.m W)) f)
    {E} (h : MeasurableSet E) (u : ℝ) :
    bill (twist S t) k u (F.m W) ⊥ (m.cell E W) = small m E f u := by
  have q : Span ∅ E := ⟨.empty,h,Set.empty_subset _⟩
  unfold bill small
  rw [show (⊥ : Sb _) = m.cell ∅ W by rw [m.cell_empty]; rfl,
    r.size q,r.due q,r.wins q,Set.sdiff_empty,setIntegral_const,smul_eq_mul,mul_one]

variable {m}

lemma bill_payout [S.Tame]
    {l : Ω → Λ} (hl : ∀ j, MeasurableSet (bin l j))
    (c : Col) (t : Toll G) (k : J) (u : ℝ)
    {U V : ∀ j, Sb (c.eval (parcel m l j 0))} {W : Λ → Width d} {n : Λ → ℕ}
    (sale : ∀ j, (stall m l j).Sale (W j) (n j)
      (S.col c ((stall m l j).m 0)) (U j) (V j))
    {f : Λ → Ω → ℝ}
    (r : ∀ j, Rated m.measure (fun E ↦ m.cell E (W j)) ((twist S t).d k (F.m (W j))) (f j)) :
    bill (twist S t) k u (S.col c (F.m 0)) (bundle m l c U) (bundle m l c V) =
      payout m (n ∘ l) (fun x ↦ f (l x) x) u := by
  rw [bill_bundle m hl c t k u sale]
  simp_rw [fun j ↦ bill_cell m k (W j) (r j) (hl j)]
  exact chunks _ hl n f (fun j ↦ (r j).int) u

variable {R : Type} [MeasurableSpace R]
  {a : Account G R} {π : Ω → R}

lemma registers_all (r : a.Registers m.measure π (fun E ↦ m.cell E 0)) (W) :
    a.Registers m.measure π (fun E ↦ m.cell E W) := by
  intro E e
  rw [← r E e]
  ext P p
  rw [a.apply _ p,a.apply _ p]
  let k := (m.cell E).flat.toInvariant
  congr 1
  refine FA.const (F := fun V ↦ a.line P (k.slice V)) ?_ (fun _ ↦ (a.line P).nonneg _) W 0
  intro X u
  have q := (a.line P).add (k.short F.patch X u)
  rw [two_mul]
  rwa [Length.bip] at q

lemma rated_all
    (r : a.Registers m.measure π (fun E ↦ m.cell E 0)) (p : Measurable π)
    {g} (i : a.Covers g) (h : Measurable g)
    {W} {k} {f} (s : Rated m.measure (fun E ↦ m.cell E W) (F.val k W) f) :
    Rated m.measure (fun E ↦ m.cell E W)
      ((twist S (a.toll i)).d k (F.m W)) (f + g ∘ π) :=
  s.add ((registers_all r W).rated p i h s.toCounts)

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
