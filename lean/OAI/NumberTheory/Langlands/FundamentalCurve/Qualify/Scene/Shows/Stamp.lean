module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Pick
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Take
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Post
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SlotPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair

/-!
# Separator at one shape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N}
variable {v : Sight B.P D}
variable [GermAPI] [TangentAPI] [SlopeTensor B.R] [B.R.Coherent]
variable {W : B.R.N}
variable {L : ℝ} {t : Tape B.P L} {s : Scene t C v}
variable {l : s.ι → (amp t W C).Label G}
variable {H : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace H]
    [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable [T2Space H]

variable {q : G →ₜ* H}

lemma Shows.stamp (showing : s.Shows l)
    (press : Press C W) (hd : IsCover B D)
    (hq : Function.Surjective q) {p} (hp : p ∈ t.uses)
    {F U : Set H} (d : Dial B D C) (h : Muted q d)
    {M η a : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : 2*a ≤ 1)
    (band : BandPass (q ⁻¹' Uᶜ) (q ⁻¹' F) a d v M η)
    (I : Box L) (len : I.band.len ≤ η)
    (c : ℝ)
    (bound : startup t (rich p I) (setSeed I d M) < a * quoteBase t I c) :
    ∀ᶠ i in s.F, ∃ f, ((l i).post q).IsSeparator I F U c f := by
  obtain ⟨hx, hy⟩ := setSeed_rat I d M hd
  filter_upwards [showing.valid, showing.take press (setSeed I d M) hp I hx hy
    ha.le (by linarith) hb (B := quoteBase t I c) (by
      rwa [show 2*a - a = a by ring])] with i valid htake
  obtain ⟨r, hr, good⟩ := htake
  obtain ⟨f, lsc, fit, eq, lo, hi⟩ := pick v I d M s.one hM hq h band len hr
  let w := (rich p I).2
  have fit' : f.pull q ≤ I.profile := fun z => fit (TimeGroup.map q z)
  obtain ⟨rat, paid⟩ := good (f.pull q) fit' (funext eq)
  rw [← valid.slotK_post showing.tape q hq] at rat paid
  have vpost := valid.post q hq
  have reg := vpost.regular_of_fit showing.tape fit rat
  refine ⟨f, reg, lsc, lo, hi, ?_⟩
  have nn (g : Profile H) : 0 ≤ g.moment :=
    MeasureTheory.integral_nonneg (fun z =>
      mul_nonneg (Real.exp_pos _).le (g.nonneg_apply z))
  calc
    _ ≤ ((l i).post q).qdeg I w f := by
      have rise := reg.runs_qdeg vpost showing.tape I w
      exact rise.ge.trans' (le_add_of_nonneg_right (mul_nonneg (rich_nonneg p I) (nn _)))
    _ ≤ _ := by
      simp only [Tape.Label.qdeg]
      rw [s.amp_mult press.one, div_le_iff₀' s.mult]
      exact paid

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
