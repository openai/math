module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.StampLoss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CosetBudget
public import OAI.NumberTheory.Langlands.PNT.Diff

/-!
# Kernel sum for a relative different

The only local-number-theoretic statement is encapsulated as
`KernelDiffAPI`. The rest is algebra of kernels and cosets.
Result: supply exactly the loss rate for the coset budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped Classical

variable {F K : GField} {p : Nat.Primes}

/-- Log root discriminant contribution, relative to `F`. -/
def relDiff (F K : GField) (p : Nat.Primes) : ℝ :=
  logPrime p * (PNT.pDiff K p - PNT.pDiff F p)

/-- Restriction of kernel to a normal subgroup, computed by
differents. -/
def KerSum (k : K.G → ℝ) (p : Nat.Primes) : Prop :=
  ∀ {F : GField} (h : F ≤ K),
    (∑ g : K.G, if GField.res h g = 1 then k g else 0) = relDiff F K p

class KernelDiffAPI : Prop where
  kernel_diff {K : GField} (v : FinPlace K) : KerSum (bandKernel v) v.p

lemma KerSum.row_cap {k : K.G → ℝ} (hk : KerSum k p) {C : Set K.G}
    (hC : Coset F K C) (a : ℝ) {g : K.G} (hg : g ∈ C) :
    graphRow k g (cap C a) = a * relDiff F K p := by
  obtain ⟨h,β,rfl⟩ := hC
  change GField.res h g = β at hg
  subst β
  rw [graphRow, ← Equiv.sum_comp (Equiv.mulLeft g), ← hk h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [cap,Set.indicator]

lemma KerSum.quad_cap {k : K.G → ℝ} (hk : KerSum k p) {C : Set K.G}
    (hC : Coset F K C) (a : ℝ) :
    graphQuad k (cap C a) / Nat.card K.G =
      a^2 / Nat.card F.G * (relDiff F K p / 2) := by
  have he :
      ∑ g, cap C a g * graphRow k g (cap C a) =
        (∑ g, cap C a g) * (a * relDiff F K p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ C
    · rw [hk.row_cap hC a hg]
    · simp [cap,hg]
  rw [graphQuad_eq, he, div_right_comm, ← div_mul_eq_mul_div, hC.cap_sum]
  ring

variable {R : Arith} {u : R.Place}

lemma Sectors.kerSum [KernelDiffAPI] {σ : u.Eval → FinPlace K} (h : Sectors σ p) :
    KerSum (meanKernel σ) p := by
  intro F hF
  let s := Finset.univ.filter fun g => GField.res hF g = 1
  have he (e : u.Eval) :
      ∑ g ∈ s, bandKernel (σ e) g = relDiff F K p := by
    simpa only [s,Finset.sum_filter,h.prime] using KernelDiffAPI.kernel_diff (σ e) hF
  rw [← Finset.sum_filter]
  change ∑ g ∈ s, ∫ e, bandKernel (σ e) g ∂u.law = _
  rw [← integral_finsetSum]
  · simp [he]
  exact fun g _ => h.integrable (fun v => bandKernel v g)

variable {s : Arith.Specialization u} {len : R.C → ℝ} {X : R.Bundle}
    {w : ℝ} {P : Profile K.G → X.Cut} {b : ℝ} {I : FBand b} {k : K.G → ℝ}

lemma StampLoss.tariff (h : StampLoss s len X 1 w P I k)
    {C : Set K.G} (hC : Coset F K C) (hk : KerSum k p)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass ≤ w) :
    LossTariff F I C a (relDiff F K p)
      (fun x => s.lossAt len X (fun g => P (stamps I x g))) where
  matrix := h.matrix hw
  single g := by
    let c := cap C a
    have hc : 0 ≤ c := cap_nonneg C ha
    let x := swapIn 0 c {g}
    have hx : 0 ≤ x := by
      intro i
      by_cases hi : i = g
      · simpa [x,swapIn,hi] using hc g
      · simp [x,swapIn,hi]
    have hxc : x ≤ c := by
      intro i
      by_cases hi : i = g
      · simp [x,swapIn,hi]
      · simpa [x,swapIn,hi] using hc i
    have hz : graphQuad k x = 0 :=
      h.quad_single (g := g) (fun i hi => by simp [x,swapIn,hi])
    rw [h.formula hx ((Profile.mass_le_mass (coat_le_coat le_rfl hxc)).trans hw),
      hz,mul_zero]
  le_full := by
    rw [h.formula (cap_nonneg C ha) hw, one_mul,
      div_mul_eq_mul_div I.moment (Nat.card K.G : ℝ), mul_div_assoc, hk.quad_cap hC]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
