module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Feature

/-!
# Uniform approximation by thin cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

open Filter Topology

variable (l : t.Label G) (s : Sample P G)

/-- Quality of approximation available for one active leaf in every box,
given mask profile sufficiently thin around z. -/
def Sharp (U : Set (TimeGroup G)) (c ε : ℝ) : Input A G → Prop
  | .jet Y =>
    ∀ {B : Box L} {w} {f : Profile G} {z}, f ≤ B.profile → f.Thin U c z →
      gap (Jet.slotJet l s B w A Y)
          ((tRight (t.S B w).gen).sub (s.act A z Y) ⊔
            (tLeft A.gen).sub (l.slotK B w f)) ≤ t.mult * f.mass * ε
  | _ => True

variable {l s} (g : Jet.GenericLaws l s)
variable {x : Input A G} {ε : ℝ}

include g in
theorem sharp (ok : x.OK s) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c > 0, Sharp l s U c ε x := by
  cases x with
  | fixed | step => exact ⟨_,univ_mem,_,one_pos,trivial⟩
  | jet Y =>
    obtain ⟨U,hU,c,hc,T⟩ := g.thin ok ε hε
    refine ⟨U,hU,c,hc,?_⟩
    intro B w f z fit thin
    have fit' : (Jet.Port.slot B).Fits w f := fit
    have n := T (a := 0) (z := z) bot_le fit'
    rw [tsub_zero, g.layer_zero fit'.valid, grCut, g.D_zero fit'.valid,
      inf_top_eq] at n
    have b : (Jet.Port.slot B).Fits w (G := G) B.profile := le_refl B.profile
    apply le_trans (gap_mono_left (le_sup_left.trans ((g.lift b).restrict ok fit).le) _)
    exact (gap_le_rdist ..).trans (n thin)

theorem Sharp.mono {U V c d} (h : Sharp l s U c ε x) (sub : V ⊆ U) (le : d ≤ c) :
    Sharp l s V d ε x := by
  cases x with
  | fixed | step => trivial
  | jet =>
    intro _ _ _ _ fit th
    exact h fit ⟨fun _ hx => sub (th.1 hx), fun i => (th.2 i).trans le⟩

include g in
theorem sharp_all {ι : Type} [Finite ι] {x : ι → Input A G}
    (ok : ∀ j, (x j).OK s) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c > 0, ∀ j, Sharp l s U c ε (x j) := by
  choose U hu c hc m using fun j => sharp g (ok j) hε
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, d ≤ c j :=
    eventually_all.mpr fun j => nhdsWithin_le_nhds (ge_mem_nhds (hc j))
  obtain ⟨d,le,p⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact ⟨_,iInter_mem.mpr hu,d,p,fun j => (m j).mono (Set.iInter_subset _ j) (le j)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
