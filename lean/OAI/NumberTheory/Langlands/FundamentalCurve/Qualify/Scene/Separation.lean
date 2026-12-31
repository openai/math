module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Shows.Stamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Small
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Separation from low prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open MeasureTheory.Langlands SetTheory.Langlands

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

omit [GermAPI] [TangentAPI] in
private lemma pick_witness {α β : Type} {P : α → β → Prop} {p : β → Prop}
    {f : Filter α} (x : β) (hx : p x) (h : ∀ᶠ i in f, P i x) :
    ∀ᶠ i in f, ∃ x, p x ∧ P i x := h.mono (fun _ hi => ⟨x, hx, hi⟩)

variable [SecondCountableTopology H]

lemma Shows.separation (showing : s.Shows l)
    (press : Press C W) (hd : IsCover B D)
    (sync : Sync D v.γ v.θ) (st : Stage B D C)
    (hq : Function.Surjective q) :
    ∀ᶠ i in s.F, ((l i).post q).Separation := by
  have : PolishSpace H := polishSpace_of_lc _
  let P (F U : Set H) (i : s.ι) :=
    IsCompact F → IsOpen U → F ⊆ U →
    ∃ δ > 0, ∀ x, 0 < x → x ≤ δ →
      ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 0) ∧
        ∀ I : Box L, I.band.len = x →
          ∃ f, ((l i).post q).IsSeparator I F U (c I.age) f
  suffices ∀ᶠ i in s.F, ∀ F U : {T : Set H // MeasurableSet T}, P F.1 U.1 i by
    filter_upwards [this] with i hi
    exact fun F U hF hU => hi ⟨F, hF.measurableSet⟩ ⟨U, hU.measurableSet⟩ hF hU
  refine gather (SmallIndex.measurableSets _) ?_
  rintro ⟨F, -⟩
  refine gather (SmallIndex.measurableSets _) ?_
  rintro ⟨U, -⟩
  change ∀ᶠ i in s.F, P F U i
  refine guardP (fun hF => guardP (fun hU => guardP ?_))
  intro sub
  obtain ⟨p, hp⟩ := s.valid.uses_nonempty
  obtain ⟨d, mute, a, radio⟩ :=
    beacon q st hU.isClosed_compl.isCompact hF.isClosed.isOpen_compl
      (compl_subset_compl.mpr sub)
  rw [compl_compl] at radio
  obtain ⟨M, hM, η, hη, band⟩ := Radio.band s.one hd sync radio
  refine pick_witness η hη (gather SmallIndex.real ?_)
  intro x
  refine guardP (fun _ => guardP ?_)
  intro small
  obtain ⟨c, lim, bound⟩ := startup_bound d s.valid hd hM p x radio.pos
  refine pick_witness c lim (gather (SmallIndex.box L) ?_)
  intro I
  refine guardP ?_
  intro len
  exact showing.stamp press hd hq hp d mute hM radio.pos
    (by linarith [radio.bound, radio.pos]) band I (len.trans_le small)
    _ (bound I len)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
