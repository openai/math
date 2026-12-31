module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Point
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Display

/-!
One-shot triangle certificate for strict prefix comparison
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}
variable {ι : Type} [Fintype ι] {g : Gallery D} {V : Voice D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Parlor g V ι E L}

open scoped NNReal
namespace Parlor

def Bounce (P : Parlor g V ι E L) (φ ψ : Degree L) (z : L) :=
  ∀ t (J : CutTilt L), J.Uses P.Plain → ∀ c : ℝ≥0, 0 < c →
    ∀ ε : ℝ, 0 < ε → ∃ y, P.Plain y ∧
      flash φ t J c y ≤ flash φ t J c z + flash ψ t J c z + ε

variable [MetricSpace L] [RankMetric L]
variable {φ ψ : Degree L} {z : L}

lemma Bounce.seen (b : P.Bounce φ ψ z) (t : ℝ) (J : CutTilt L) (h : J.Uses P.Seen)
    {c : ℝ≥0} (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ y, P.Plain y ∧ flash φ t J c y ≤ flash φ t J c z + flash ψ t J c z + ε := by
  obtain ⟨K,k,l⟩ := CutTilt.exists_near_uses J {x | P.Plain x} h
    (show 0 < ε / 13 by positivity)
  obtain ⟨y,p,r⟩ := b t K l c hc (ε/13) (by positivity)
  refine ⟨y,p,?_⟩
  linarith [flash.near φ t c y k,
    flash.near φ t c z k.symm, flash.near ψ t c z k.symm]

lemma Bounce.bound (e : P.Bounce φ ψ z) {a b} (ha : P.Seen a) (hb : P.Seen b)
    (h : a ≤ b) (t : ℝ) fa fb ga gb {ε : ℝ} (he : 0 < ε) :
    let p := ((φ.slice h fa fb).hn.gt t).val
    let q := ((ψ.slice h ga gb).hn.gt t).val
    ∃ y, P.Plain y ∧ dist p y ≤ dist p z + dist q z + ε := by
  have w : 0 < ε / 4 := by positivity
  have w' : ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,⟨cp,f⟩,g⟩ := ((w'.and (flash.point φ (-t) h fa fb w)).and
    (flash.point ψ (-t) h ga gb w)).exists
  have cp' : (0:ℝ) < c := NNReal.coe_pos.mpr cp
  obtain ⟨r,i,j⟩ := (f.and g).exists
  rw [neg_neg] at i j
  obtain ⟨y,v,k⟩ := e.seen (-t+r) [(r,a),(r,b)] (by simp [ha,hb]) cp (mul_pos cp' w)
  dsimp only
  refine ⟨y,v,?_⟩
  simp only [RankMetric.dist_eq_rdist]
  apply le_of_mul_le_mul_left _ cp'
  linarith [(abs_le.mp (i y)).1, (abs_le.mp (i z)).2, (abs_le.mp (j z)).2]

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
