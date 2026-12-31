module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Signal
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.FacetJet
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Crop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Cover a narrow upper box by thin cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open Filter Set Topology

section
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G] [BorelSpace G]

lemma overlay [Nonempty G] (P : Set G → Prop)
    (join : ∀ s t, MeasurableSet s → MeasurableSet t → P (s ∩ t) → P (s ∩ tᶜ) → P s)
    (ok : ∀ x, ∃ U ∈ 𝓝 x, ∀ s, MeasurableSet s → s ⊆ U → P s) : P univ := by
  choose U mem good using ok
  choose t sub op contains using fun x => mem_nhds_iff.mp (mem x)
  have aux (K : Finset G) : ∀ s, MeasurableSet s → s ⊆ ⋃ x ∈ K, t x → P s := by
    classical
    induction K using Finset.induction_on with
    | empty =>
      exact fun s hs h => good (Classical.ofNonempty) s hs (h.trans (by simp))
    | @insert x K _ ih =>
      intro s hs h
      rw [Finset.set_biUnion_insert] at h
      have mt := (op x).measurableSet
      exact join _ _ hs mt (good x _ (hs.inter mt) (inter_subset_right.trans (sub x)))
        (ih _ (hs.inter mt.compl) (fun _ h' => (h h'.1).resolve_left h'.2))
  obtain ⟨K,h⟩ := isCompact_univ.elim_finite_subcover t op
    (fun x _ => mem_iUnion.mpr ⟨x, contains x⟩)
  exact aux K univ .univ h

variable [Group G] [IsTopologicalGroup G] {L c : ℝ}

omit [BorelSpace G] in
lemma focus {U : Set (TimeGroup G)} (hu : U ∈ 𝓝 1) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (B : Box L), B.band.len ≤ ρ → B.age ≤ ρ →
      ∀ x : G, ∃ V ∈ 𝓝 x, ∀ s (hs : MeasurableSet s), s ⊆ V →
        ∃ z, (B.bar hs).Thin U c z := by
  obtain ⟨I,m,V,h,sub⟩ := mem_nhds_prod_iff.mp hu
  change (Multiplicative.ofAdd ⁻¹' I) ∈ 𝓝 (0 : ℝ) at m
  obtain ⟨δ,pos,d⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  refine ⟨min δ c,lt_min pos hc, fun B len age x => ⟨(· * x⁻¹) ⁻¹' V,
    (continuous_mul_const x⁻¹).continuousAt.preimage_mem_nhds (by simpa), ?_⟩⟩
  intro s hs sv
  refine ⟨(Multiplicative.ofAdd B.band.lo,x), ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨l,r⟩,p⟩ := (B.bar_pos_iff hs).mp
      ((B.bar hs).nonneg z |>.lt_of_ne (Ne.symm hz))
    refine sub ⟨d (a := z.1.toAdd - B.band.lo) ?_, sv p⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr l)]
    exact (sub_le_sub r (le_refl B.band.lo)).trans (len.trans (min_le_left ..))
  · intro z
    by_cases k : 0 < B.bar hs z
    · rw [B.bar_mem hs ((B.bar_pos_iff hs).mp k)]
      exact age.trans (min_le_right ..)
    linarith

end

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

variable [LengthComplete R.G] {ε : ℝ}

omit [LengthComplete R.G] in
def Clear (_h : r.Player C Y) (B : Box L) (ε : ℝ) : Prop :=
  ∀ {p}, p ∈ r.motion.retained → ∀ {w a b}, a ≤ b → ∀ {N}, r.Seated B w p a b N →
    rk Y * rk N -
      rk (P.sp p a b (C.tensor (r.S B w)) (r.arrayJet B w C Y) ⊓
        (P.place p).rgt a b C (r.S B w) N) ≤
      rk (⊤ : Sb (r.win B w p a b)) * ε

lemma clear (pos : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ B : Box L, B.band.len ≤ ρ → B.age ≤ ρ → h.Clear B ε := by
  obtain ⟨U,hu,c,hc,thin⟩ := h.thin pos
  obtain ⟨ρ,pr,k⟩ := focus (L := L) hu hc
  refine ⟨ρ,pr, ?_⟩
  intro A len age q hq v x y xy Z n
  suffices h.Signal Z ε univ by simpa only [Signal,h.ready.column_top hq,inf_top_eq] using this
  refine overlay _ (fun _ _ => h.signal_join hq xy n) ?_
  intro pnt
  obtain ⟨V,m,g⟩ := k A len age pnt
  refine ⟨V,m,?_⟩
  intro s hs sub
  obtain ⟨z,sm⟩ := g s hs sub
  apply h.signal hq z
  rw [cell, r.mask_eq _ _ (pane hs)]
  simpa only [h.ready.facet_profile, Sb.rk_bot, sub_zero, AF.sub_bot, grCut, sup_bot_eq] using
    thin A v z (fun _ => crop_le A.profile (pane hs).compl) (fun _ => le_rfl)
      (fun _ => by rw [crop_sub _ (pane hs), stripe _ hs]; exact sm)

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
