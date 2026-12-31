module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Fog
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! # Labels of the renewed tape -/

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

namespace Scene

open _root_.MeasureTheory
open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [GoodModelAPI]
variable (s : Scene B a Q)
variable {p q : Nat.Primes} {u v w : ℝ} {A C D : Box L}
variable {f g : Profile G}

lemma has_stain (A : Box L) (w) (f) : ∃ z, (s.wall A w).Cut (B.fog A w f) z :=
  (s.wall A w).exists_Cut_of_tight (s.toLive.fog_tight A w f)

def stain (A : Box L) (w) (f) := (s.has_stain A w f).choose

lemma stain_spec (A : Box L) (w) (f) :
    (s.wall A w).Cut (B.fog A w f) (s.stain A w f) :=
  (s.has_stain A w f).choose_spec

lemma stain_law (A : Box L) (w) : Tape.IsSlotKernel (s.stain A w) A s.tape.mult where
  nonneg := by rw [s.mult]; norm_num
  zero :=
    (s.stain_spec ..).unique ((s.wall A w).Cut_top.congr (.of_forall fun i =>
      ((B.q i).glazing ..).zero.symm))
  sup f g :=
    (s.stain_spec ..).unique (((s.stain_spec A w f).inf (s.stain_spec A w g)).congr
      (.of_forall fun i => ((B.q i).glaze_sup ..).symm))
  gap_le f g := by
    rw [s.mult]
    exact le_of_tendsto_of_tendsto' ((s.stain_spec A w f).tendsto_gap (s.stain_spec A w g))
      (s.toLive.rank.mul_const _) fun i => ((B.q i).glazing ..).gap_le f g
  profile :=
    (s.stain_spec ..).unique ((s.wall A w).Cut_bot.congr (.of_forall fun i =>
      ((B.q i).glazing ..).profile.symm))
  rank f := by
    rw [s.mult]
    exact tendsto_nhds_unique ((s.wall A w).Cut_top.tendsto_rk.sub (s.stain_spec A w f).tendsto_rk)
      ((s.toLive.rank.mul_const _).congr fun i => ((B.q i).glaze_rank ..).symm)

lemma stain_fit (h : C ≤ A) (w) (fit : f ≤ C.profile) :
    s.stain A w f = (s.tape.resG A C w).pull (s.stain C w f) := by
  rw [Tape.resG, ← s.res]
  exact (s.stain_spec ..).unique
    ((((s.wall ..).GenMor_mor _ _).pull (s.stain_spec ..)).congr
      (.of_forall fun i => ((B.q i).glaze_res_fit _ h fit).symm))

lemma stain_rad (hp : p ∈ s.tape.uses) (h : u ≤ w) (A : Box L) (f) :
    (s.tape.radSG p A u w).push (s.stain A u f) ≤ s.stain A w f := by
  rw [s.uses] at hp
  rw [Tape.radSG, ← s.rad]
  exact (((s.wall ..).GenMor_mor _ _).push (s.stain_spec ..)).mono (s.stain_spec ..)
    (.of_forall fun i => (B.q i).glaze_rad_le hp (by gcongr) A f)

open Classical in
def label : s.tape.Label G where
  cell A w E := if h : MeasurableSet E then s.stain A w (A.bar h.compl) else ⊥

variable {E F : Set G}

lemma cell (A : Box L) (w) (h : MeasurableSet E) :
    s.label.cell A w E = s.stain A w (A.bar h.compl) := dite_eq_left h

lemma label_valid : s.label.Valid where
  inter A w E F h k := by
    rw [s.cell _ _ (h.inter k), s.cell _ _ h, s.cell _ _ k, ← (s.stain_law ..).sup]
    congr 1
    apply le_antisymm _ (sup_le
      (Box.bar_mono _ _ le_rfl (Set.compl_subset_compl.mpr Set.inter_subset_left))
      (Box.bar_mono _ _ le_rfl (Set.compl_subset_compl.mpr Set.inter_subset_right)))
    intro z
    by_cases hz : z.1.toAdd ∈ A.band.region ∧ z.2 ∈ (E ∩ F)ᶜ
    · rw [A.bar_mem _ hz, Profile.sup_apply]
      obtain ⟨hz,hn⟩ := hz
      rw [Set.compl_inter] at hn
      rcases hn with hn|hn
      · rw [A.bar_mem _ ⟨hz,hn⟩]
        exact le_sup_left
      · rw [A.bar_mem k.compl ⟨hz,hn⟩]
        exact le_sup_right
    · rw [A.bar_notMem _ hz]
      exact Profile.nonneg _ _
  rank A w E h := by
    rw [s.cell _ _ h]
    have eq := (s.stain_law A w).rank_fit (Box.bar_le_profile h.compl)
    rw [Box.mass_bar, measureReal_compl h, probReal_univ] at eq
    have r : rk (⊤ : (s.tape.S A w).Cut) = (s.tape.S A w).rank := Sb.rk_top _
    rw [r,s.valid.rankS] at eq
    rw [s.valid.rankS]
    change rk (s.stain ..) = _
    linarith
  res {A C} w {E} le h := by
    rw [s.cell _ _ h, s.cell _ _ h, Mor.push_le_iff, ← s.stain_fit le _ (Box.bar_le_profile _)]
    exact (s.stain_law ..).toIsKernel.anti (Box.bar_mono _ _ le (by rfl))
  rad {p} A {u w E} hp le h := by
    rw [s.cell _ _ h, s.cell _ _ h]
    exact s.stain_rad hp le A _

lemma test (le : C ≤ A) (w) (h : MeasurableSet E) :
    s.label.test A C w E = s.stain A w (C.bar h) := by
  rw [Tape.Label.test, s.cell _ _ h.compl, ← s.stain_fit le _ (Box.bar_le_profile _)]
  congr 2
  exact compl_compl E

variable [LengthComplete T.G]

lemma stain_eq (A : Box L) (w f) :
    s.stain A w f = s.label.slotK A w f := by
  have h := s.label_valid
  apply eq_of_le_of_rk_ge
  · refine h.le_slot s.valid _ _ _ _ (fun C le E he => ?_)
    rw [s.test le _ he]
    exact (s.stain_law ..).gap_le ..
  · linarith [(s.stain_law A w).rank f, (h.slot_laws s.valid A w).rank f]

lemma postmark (A : Box L) (w) (f) :
    (s.wall A w).Cut (B.fog A w f) (s.label.slotK A w f) := by
  rw [← s.stain_eq]
  exact s.stain_spec ..

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
