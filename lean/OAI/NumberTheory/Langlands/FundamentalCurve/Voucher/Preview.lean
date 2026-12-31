module

import OAI.NumberTheory.Langlands.TapePrimes

public import OAI.NumberTheory.Langlands.Shortage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Session
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Escape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UpperBreak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! # Previewing via truncated wall slots -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
open Renewal

abbrev auxFilter (U : UFrame I) := UFrame.omega.prod U

lemma snd_aux (U : UFrame I) : Tendsto Prod.snd (auxFilter U).f U.f :=
  (UFrame.omega.prodSnd U).tendsto

namespace Batch

variable (B)

def aux : Batch (ℕ × I) k where
  X i := B.X i.2
  q i := B.q i.2
  b i := B.b i.2

@[no_expose] def cut (A : Box L) (w : ℝ) (i : ℕ × I) :=
  (B.wall A w i.2).upperBreak i.1

abbrev low (A : Box L) (w : ℝ) (i : ℕ × I) : R.Bundle := (B.cut A w i).low

namespace Live
variable {B}
variable (h : B.Live U)
include h

lemma aux_live : B.aux.Live (auxFilter U) where
  tall := h.tall.comp (snd_aux _)
  err := h.err.comp (snd_aux _)
  peak := h.peak.comp (snd_aux _)

variable [HaveTapeDepth]

lemma warm (A : Box L) {w} (hw : A.mass ≤ w) :
    Tendsto (fun i => (B.wall A w i).dNeg 0) U.f (𝓝 0) := by
  obtain ⟨p,hp⟩ := (infinite_of_isSparse_compl k.tape.sparse).nonempty
  have t := h.error.const_mul (A.upperDepth p A.mass)
  rw [mul_zero] at t
  apply squeeze_zero' (Eventually.of_forall fun _ => Bundle.dNeg_nonneg ..) _ t
  filter_upwards [h.wide w] with i hi
  exact ((B.q i).mild A hp hi).trans (mul_le_mul_of_nonneg_left
    (Bundle.dNeg_monotone _ (by linarith)) (A.upperDepth_nonneg p A.mass_pos.le))

lemma lower (A : Box L) (w) :
    ∃ x ≤ 0, Tendsto (fun i => (B.wall A w i).dNeg x) U.f (𝓝 0) := by
  rcases le_total A.mass w with hw|hw
  · exact ⟨_,le_rfl,h.warm A hw⟩
  obtain ⟨p,hp⟩ := (infinite_of_isSparse_compl k.tape.sparse).nonempty
  refine ⟨0 - A.upperDepth p (A.mass - w),
    sub_le_self _ (A.upperDepth_nonneg p (sub_nonneg.mpr hw)),?_⟩
  apply squeeze_zero (fun _ => Bundle.dNeg_nonneg ..) _ (h.warm A le_rfl)
  intro i
  rw [← add_sub_add_left_eq_sub A.mass w (B.b i)]
  exact (B.q i).reverse A hp (by linarith) _

lemma side (A : Box L) (w) : OneSided U (B.wall A w) := by
  obtain ⟨x,hx,t⟩ := h.lower A w
  constructor
  · exact ⟨_, (h.wall_rank A w).eventually (ge_mem_nhds (lt_add_one _))⟩
  · have plus := t.add ((h.wall_deg A w).sub ((h.wall_rank A w).const_mul x))
    simp only [Bundle.dNeg,sub_add_cancel] at plus
    exact ⟨_,(plus.eventually (ge_mem_nhds (lt_add_one _))).mono fun _ hi =>
      (Bundle.dPlus_antitone _ hx).trans hi⟩
  · exact fun _ e => ⟨x,t.eventually (ge_mem_nhds e)⟩

lemma escape_mono (A : Box L) {u w} (hu : u ≤ w) :
    escape U (B.wall A u) ≤ escape U (B.wall A w) := by
  obtain ⟨p,hp⟩ := (infinite_of_isSparse_compl k.tape.sparse).nonempty
  apply OneSided.escape_mono (h.side ..)
  intro t
  exact ⟨t,Eventually.of_forall fun i =>
    Bundle.dPlus_monic _ _ ((B.q i).rad_monic (k.box ..) hp (by linarith)) _⟩

lemma low_data (A : Box L) (w) :
    UI (auxFilter U) (B.low A w) ∧
    Tendsto (fun i => (B.low A w i).rank) (auxFilter U).f (𝓝 A.mass) ∧
    Tendsto (fun i => (B.low A w i).deg) (auxFilter U).f
      (𝓝 ((t.S A w).deg - escape U (B.wall A w))) := by
  obtain ⟨ui,r,d⟩ := (h.side A w).truncate
    (fun i => (B.cut A w i).high) (B.low A w)
    (fun i => (B.cut A w i).incl) (fun i => (B.cut A w i).proj)
    (Eventually.of_forall fun i => (B.cut A w i).short)
    (Eventually.of_forall fun i => (B.cut A w i).peak.ge)
  refine ⟨ui,?_,?_⟩
  · simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using
      ((h.wall_rank A w).comp (snd_aux _)).sub r
  · simpa only [Function.comp_def,sub_sub_cancel] using
      ((h.wall_deg A w).comp (snd_aux _)).sub d

theorem exists_preview {T : Arith} {Q : PrimePlaces T}
    {a : Passage (auxFilter U) (fun _ => R) T}
    (e : ∀ p, PlaceBridge a (fun _ => P.place p) (Q.place p))
    (vq : Q.ValidOn t.uses) :
    ∃ s : Session B.aux a Q, ∀ A w,
      (s.dst A w).deg = (t.S A w).deg - escape U (B.wall A w) := by
  choose ui r d using h.low_data
  let sh (A) (w) : Canopy a (B.aux.wall A w) (a.lim (ui A w)) := {
    roof := B.low A w
    pad := fun i => (B.cut A w i).proj
    onto := Eventually.of_forall fun i => (B.cut A w i).short.epic
    rank := by
      rw [tendsto_nhds_unique (a.bridge (ui A w)).tendsto_rank (r A w)]
      exact h.aux_live.wall_rank ..
    over := a.bridge (ui A w) }
  have deg (A) (w) := tendsto_nhds_unique (a.bridge (ui A w)).tendsto_deg (d A w)
  refine ⟨⟨h.aux_live,e,vq,fun A w => a.lim (ui A w),sh,?_,?_,?_⟩,deg⟩
  · intro A C u w f
    choose g he using fun i => Bundle.upperBreak_map _ _ i.1 (f i)
    exact ⟨_,g,Eventually.of_forall he,rfl⟩
  · intro A w
    rw [deg]
    exact sub_le_self _ (h.side A w).escape_nonneg
  · intro A u w hw
    rw [deg,deg]
    linarith [h.escape_mono A hw]

end Live
end Batch
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
