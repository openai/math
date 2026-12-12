module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ArithmeticGates
public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireProducts
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Puiseux Filter

structure Job (K : Type) [Field K] extends PrescribedBranch K where
  X : Reg ℕ
  A : Seed (Fleet Bool K) X
  D : Seed (Fleet Bool K) X

variable {K : Type} [Field K] {ι : Type}

abbrev PrescribedBranch.port (a : PrescribedBranch K) (σ : K →+* ℂ) (θ : Spin) :=
  Port.tinted σ a.e a.S θ

abbrev PrescribedBranch.play (a : PrescribedBranch K) (b : ChargeScale ι) (σ : K →+* ℂ) (θ : ι → Spin) :=
  pilot b.arch (fun i => a.port σ (θ i))

/-- Uniform-in-phase cost and determinant. -/
def PrescribedBranch.Sturdy (a : PrescribedBranch K) (σ : K →+* ℂ) (t c : ℝ)
    {Y : Type} [DecidableEq Y] [Fintype Y] (g : Air Bool K Y) : Prop :=
  ∀ θ, (a.port σ θ).Rated t c g ∧ ‖((a.port σ θ).evalM g.val).det‖ = 1

lemma PrescribedBranch.Sturdy.mono {Y : Type} [DecidableEq Y] [Fintype Y]
    {a : PrescribedBranch K} {σ : K →+* ℂ} {t c : ℝ} {g : Air Bool K Y}
    (h : a.Sturdy σ t c g) {d : ℝ} (ht : 0 < t) (hd : c ≤ d) :
    a.Sturdy σ t d g :=
  fun θ => ⟨(h θ).1.mono ht hd, (h θ).2⟩

namespace Job

def Both (j : Job K) (p : ∀ X : Reg ℕ, Fleet Bool K X → Prop) :=
  j.A.All p ∧ j.D.All p

/-- Uniform-in-phase cost and determinant in a realization, on all primitives. -/
def Rated (j : Job K) (k : ℝ) (n N : ℕ) (σ : K →+* ℂ) (ℓ : Filter ℕ) :=
  ∀ᶠ b in ℓ, j.Both fun _ g => j.Sturdy σ (tick b) (N * signal k n) (g b)

/-- Format at k, n. -/
structure Form (j : Job K) (k : ℝ) (n N : ℕ) : Prop where
  crew : Crew tick atTop k (signal k n) N j.X
  depthA : j.A.depth ≤ N
  depthD : j.D.depth ≤ N
  tepid : ∃ L : ℕ, 1 < L ∧ j.A.Tepid atTop L (N*k) ∧ j.D.Tepid atTop L (N*k)

/-- Coefficient budget at one index (for extracting estimates
on coefficients of the tests). -/
def Carries [NumberField K] (j : Job K) (b : ℕ) (s : GrowthBudget K j.e) :=
  j.Both fun _ g => s.Carries (g b)

/-- Setup for a comparison. η here is an error *rate* (not the mode
parameter). Budgets are independent of sampled thermal prices or places.
s.pit and s.delta are computed at charge tick b where applicable. -/
structure Setup [NumberField K] (j : Job K) (k : ℝ) (n N : ℕ) (η : ℝ)
    : Prop extends j.Form k n N where
  depth : ∀ t, 0 < j.S t
  price : ∀ᶠ b : ℕ in atTop, ∃ s : GrowthBudget K j.e,
    j.Carries b s ∧
    tick b * s.pit j.S ≤ N * signal k n ∧
    1/k + s.delta (tick b) (signal k n) j.S ≤ η

variable {j : Job K} {σ : K →+* ℂ} {k : ℝ} {n N M : ℕ}

lemma Both.imp {p q : ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (h : j.Both p) (hq : ∀ X g, p X g → q X g) : j.Both q :=
  ⟨h.1.imp hq, h.2.imp hq⟩

lemma Rated.mono {ℓ : Filter ℕ} (h : j.Rated k n N σ ℓ)
    (hk : 1 < k) (hN : N ≤ M) : j.Rated k n M σ ℓ :=
  Filter.Eventually.mono h fun b hb =>
    hb.imp fun _ _ g => g.mono (tick_pos b)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (signal_pos hk n).le)

lemma Form.mono (h : j.Form k n N) (hk : 0 ≤ k) (hN : N ≤ M) :
    j.Form k n M := by
  obtain ⟨L,l,ta,td⟩ := h.tepid
  have hm := Nat.cast_le (α := ℝ) |>.mpr hN
  have hm' := mul_le_mul_of_nonneg_right hm hk
  exact ⟨h.crew.mono hm, h.depthA.trans hN, h.depthD.trans hN, L, l,
    ta.mono hm', td.mono hm'⟩

lemma Setup.mono [NumberField K] {η ξ : ℝ} (h : j.Setup k n N η)
    (hk : 1 < k) (hN : N ≤ M) (hx : η ≤ ξ) : j.Setup k n M ξ :=
  ⟨h.toForm.mono (zero_le_one.trans hk.le) hN, h.depth, h.price.mono fun _ =>
    fun ⟨s, hs, hp, hd⟩ => ⟨s, hs,
      hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (signal_pos hk n).le),
      hd.trans hx⟩⟩

end Job
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
