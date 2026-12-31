module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pack
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Sheet pieces saw apart in phase

Helpers for sheet interpolation and reset at the wild place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed

open Restr Sparse

variable {G ι : Type} (Q : Meshed G ι) (P : PhaseData G)

theorem label_mem_stack (z : Q.Vert) : Q.label z ∈ (Q.stack P (Q.pieceOf P z)).labels :=
  PhaseData.mem_fiber.mpr ⟨z.2.property, rfl⟩

/-- Slot of a label in a piece. -/
def slot (i : Q.Piece P) (g : ↥(Q.stack P i).labels) : Q.Vert :=
  (i.1, ⟨g, (PhaseData.mem_fiber.mp g.property).1⟩)

theorem pieceOf_slot (i : Q.Piece P) (g) : Q.pieceOf P (Q.slot P i g) = i :=
  Prod.ext rfl (Subtype.ext (PhaseData.mem_fiber.mp g.property).2)

theorem exists_slot (i : Q.Piece P) (z : Q.Vert) :
    (∃ g, Q.slot P i g = z) ↔ Q.pieceOf P z = i := by
  constructor
  · rintro ⟨g, rfl⟩
    exact Q.pieceOf_slot P i g
  · rintro rfl
    exact ⟨⟨_, Q.label_mem_stack P z⟩, rfl⟩

theorem slot_injective (i : Q.Piece P) : Function.Injective (Q.slot P i) :=
  fun _ _ h => Subtype.ext (congrArg Q.label h)

theorem sum_slot [Fintype ι] {M : Type*} [AddCommMonoid M] (F : Q.Vert → M) :
    ∑ i, ∑ g, F (Q.slot P i g) = ∑ z, F z := by
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_equiv (Equiv.ofBijective (fun p => Q.slot P p.1 p.2) ⟨?_, ?_⟩) _ F (fun _ => rfl)
  · rintro ⟨i, g⟩ ⟨j, h⟩ he
    have : i = j := by simpa [Q.pieceOf_slot] using congrArg (Q.pieceOf P) he
    subst j
    exact congrArg _ (Q.slot_injective P i he)
  · intro z
    exact ⟨⟨_, _, Q.label_mem_stack P z⟩, rfl⟩

theorem slotBand_le (z : Q.Vert) : Q.slotBand z ≤ Q.pieceBand P (Q.pieceOf P z) :=
  fun _ hp => ⟨hp.1, hp.2.symm ▸ Q.label_mem_stack P z⟩

theorem pieceBand_profile (i : Q.Piece P) (w : ℝ) :
    (Q.pieceBand P i).profile w = ∑ g, (Q.slotBand (Q.slot P i g)).profile w := by
  classical
  ext s h
  simp only [StepProfile.sum_apply, Band.profile_apply]
  split
  next hp =>
    symm
    rw [Finset.sum_eq_single_of_mem ⟨h, hp.2⟩ (Finset.mem_univ _)]
    · exact ite_eq_left ⟨hp.1, rfl⟩
    · intro g _ hn
      exact ite_eq_right (fun he => hn (Subtype.ext he.2.symm))
  next hp =>
    symm
    refine Finset.sum_eq_zero fun g _ => ite_eq_right (fun he => hp ?_)
    rw [← Q.pieceOf_slot P i g]
    exact Q.slotBand_le P _ he

theorem mass_pieceBand [Finite G] (i : Q.Piece P) (w : ℝ) :
    mass w (Q.pieceBand P i) = ∑ g, mass w (Q.slotBand (Q.slot P i g)) := by
  have h := congrArg StepProfile.mass (Q.pieceBand_profile P i 1)
  simp only [StepProfile.mass_sum, Band.mass_profile, max_eq_left zero_le_one, one_mul] at h
  simp [mass, h, Finset.mul_sum, Finset.sum_div]

theorem slopes_pieceBand (i : Q.Piece P) :
    (Q.pieceBand P i).slopes = Set.Ico (Q.cell i.1).lo (Q.cell i.1).hi := by
  obtain ⟨g, hg⟩ := PhaseData.mem_rows.mp i.2.property
  exact Set.ext (fun _ => ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨g, h, hg⟩⟩)

variable {Q P} {f k : ℕ}

namespace Sheet

variable (h : Q.Sheet P f k) (v : P.Valid)

include h

theorem valid_stack {span : ℝ} (hs : 1 / 10 ≤ span) (i : Q.Piece P) :
    (Q.stack P i).Valid P span where
  lt := h.partition.pos i.1
  short := (h.fine i.1).trans hs
  labels := PhaseData.mem_rows.mp i.2.property
  row _ hg _ hh := (PhaseData.mem_fiber.mp hg).2.trans (PhaseData.mem_fiber.mp hh).2.symm

theorem card_stack (i : Q.Piece P) : (Q.stack P i).card = k :=
  congrArg Nat.cast (h.regular.count (PhaseData.mem_rows.mp i.2.property))

theorem left_pieceBand (i : Q.Piece P) : (Q.pieceBand P i).left = (Q.cell i.1).lo := by
  simp [Band.left, Q.slopes_pieceBand, (h.partition.pos i.1).lt]

theorem right_pieceBand (i : Q.Piece P) : (Q.pieceBand P i).right = (Q.cell i.1).hi := by
  simp [Band.right, Q.slopes_pieceBand, (h.partition.pos i.1).lt]

variable {V A : Type} {W : World V A G}

theorem short_pieceBand (hs : 1 / 10 ≤ W.span) (i : Q.Piece P) :
    W.Short (Q.pieceBand P i) := by
  rw [World.Short, Band.span, h.left_pieceBand, h.right_pieceBand]
  exact (h.fine i.1).trans hs

theorem short_slotBand (hs : 1 / 10 ≤ W.span) (z : Q.Vert) :
    W.Short (Q.slotBand z) :=
  (Band.span_mono (Q.slotBand_le P z)).trans (h.short_pieceBand hs _)

variable [Finite G]

theorem highOrd_nonneg {H : ℝ} (hH : 0 ≤ H) : 0 ≤ Q.highOrd H :=
  div_nonneg hH h.toGood.horiz_pos.le

theorem mass_slotBand (H : ℝ) (z : Q.Vert) :
    mass (Q.highOrd H) (Q.slotBand z) = Q.highMass H z := by
  rw [mass, slotBand, Band.mass_one, ← Seg.span, max_eq_left (h.good.seg_pos z).span_pos.le,
      ← mul_div_assoc]
  simpa [Scale.vol, breadth, Seg.span] using (h.good.highMass_eq ⟨1, 1, H, 1⟩ z).symm

theorem sum_mass_slotBand [Fintype ι] (H : ℝ) :
    ∑ z, mass (Q.highOrd H) (Q.slotBand z) = H := by
  simp only [h.mass_slotBand, h.good.sum_highMass]

theorem sum_mass_pieceBand [Fintype ι] (H : ℝ) :
    ∑ i, mass (Q.highOrd H) (Q.pieceBand P i) = H := by
  simp only [Q.mass_pieceBand]
  exact (Q.sum_slot P (fun z => mass (Q.highOrd H) (Q.slotBand z))).trans (h.sum_mass_slotBand H)

omit [Finite G] in
open Classical in
private theorem raw_eq (w s : ℝ) (r : P.Row) (i : Q.Piece P) :
    P.raw ((Q.pieceBand P i).profile w) s r =
      if s ∈ Q.cell i.1 ∧ r = i.2 then max w 0 * k else 0 := by
  rw [P.raw_apply, tsum_eq_sum (s := P.fiber Q.S i.2)]
  · split
    next hs =>
      rw [Finset.sum_congr rfl (g := fun _ => max w 0)]
      · rw [Finset.sum_const, h.regular.count (PhaseData.mem_rows.mp i.2.property),
            nsmul_eq_mul, mul_comm]
      · intro g hg
        rw [ite_eq_left ((PhaseData.mem_fiber.mp hg).2.trans hs.2.symm), Band.profile_apply,
          ite_eq_left ⟨hs.1, hg⟩]
    next hs =>
      refine Finset.sum_eq_zero (fun g hg => ?_)
      split
      next he =>
        rw [Band.profile_apply]
        exact ite_eq_right (fun hp => hs ⟨hp.1, he.symm.trans (PhaseData.mem_fiber.mp hg).2⟩)
      · rfl
  · intro g hg
    split
    · rw [Band.profile_apply]
      exact ite_eq_right (fun hp => hg hp.2)
    · rfl

omit [Finite G] in
theorem fold_zero (w s : ℝ) {r : P.Row} (hr : r ∉ P.support Q.S) (i : Q.Piece P) :
    P.fold ((Q.pieceBand P i).profile w) s r = 0 := by
  rw [PhaseData.fold, StepProfile.fold, tsum_congr (g := fun _ => 0), tsum_zero]
  intro n
  rw [h.raw_eq, ite_eq_right]
  rintro ⟨-, he⟩
  exact hr (PhaseData.mem_support_iff_fiber.mpr ⟨n, he.symm ▸ PhaseData.mem_rows.mp i.2.property⟩)

include v

omit [Finite G] in
open Classical in
private theorem exists_piece (s : ℝ) {r : P.Row} (hr : r ∈ P.support Q.S) :
    ∃ i : Q.Piece P, ∀ j w,
      P.fold ((Q.pieceBand P j).profile w) s r = if j = i then max w 0 * k else 0 := by
  have hu := h.regular.unique_phase v.L_pos hr Q.I.lo s
  rw [← h.span_eq, Seg.span, add_sub_cancel] at hu
  obtain ⟨n, ⟨hs, hf⟩, hu⟩ := hu
  obtain ⟨c, hc⟩ := h.partition.cover hs
  let i : Q.Piece P := (c, ⟨_, PhaseData.mem_rows.mpr hf⟩)
  refine ⟨i, fun j w => ?_⟩
  rw [PhaseData.fold, StepProfile.fold, tsum_eq_single n]
  · rw [h.raw_eq]
    split
    next hj =>
      have : j = i := Prod.ext (h.partition.unique ⟨_, hj.1, hc⟩) (Subtype.ext hj.2.symm)
      rw [ite_eq_left this]
    next hj =>
      rw [ite_eq_right]
      rintro rfl
      exact hj ⟨hc, rfl⟩
  · intro m hm
    rw [h.raw_eq, ite_eq_right]
    rintro ⟨hs', he⟩
    exact hm (hu m ⟨Seg.mem_mono (h.partition.le j.1) hs',
      he.symm ▸ PhaseData.mem_rows.mp j.2.property⟩)

omit [Finite G] in
theorem apart (w : ℝ) :
    Pairwise fun i j => P.Apart ((Q.pieceBand P i).profile w) ((Q.pieceBand P j).profile w) := by
  intro i j hij s r
  by_cases hr : r ∈ P.support Q.S
  · obtain ⟨z, hz⟩ := h.exists_piece v s hr
    rw [hz, hz]
    by_cases hi : i = z
    · exact Or.inr (ite_eq_right (fun hj => hij (hi.trans hj.symm)))
    · exact Or.inl (ite_eq_right hi)
  · exact Or.inl (h.fold_zero w s hr _)

variable [Fintype ι]

theorem fold {w : ℝ} (hw : 0 ≤ w) (s : ℝ) {r : P.Row} (hr : r ∈ P.support Q.S) :
    P.fold (∑ i, (Q.pieceBand P i).profile w) s r = w * k := by
  obtain ⟨i, hi⟩ := h.exists_piece v s hr
  simp [P.fold_sum v.L_pos, hi, max_eq_left hw]

theorem uniform {w : ℝ} (hw : 0 ≤ w) :
    P.Uniform (∑ i, (Q.pieceBand P i).profile w) := by
  intro s t r
  by_cases hr : r ∈ P.support Q.S
  · rw [h.fold v hw s hr, h.fold v hw t hr]
  · simp [P.fold_sum v.L_pos, h.fold_zero w _ hr]

open MeasureTheory in
/-- Calibrate fill height by horizontal area. This also computes the height
in the partial-support case, by the proportion of occupied circles. -/
theorem area (H : ℝ) :
    Q.highOrd H * k * (P.L / P.e) * Nat.card (P.support Q.S) = H * Nat.card P.Row := by
  classical
  suffices Q.highOrd 1 * k * (P.L / P.e) * Nat.card (P.support Q.S) = Nat.card P.Row by
    rw [show Q.highOrd H = H * Q.highOrd 1 by simp [Side.highOrd, div_eq_mul_inv], ← this]
    ring
  let w := Q.highOrd 1
  have hw : 0 ≤ w := h.highOrd_nonneg zero_le_one
  let F := ∑ i, (Q.pieceBand P i).profile w
  have hm : F.mass = (Nat.card G : ℝ) := by
    have : F.mass / (Nat.card G : ℝ) = 1 := by
      simp only [F, StepProfile.mass_sum, Band.mass_profile, max_eq_left hw, Finset.sum_div,
        mul_div_assoc]
      exact h.sum_mass_pieceBand 1
    rwa [div_eq_one_iff_eq h.toGood.natCard_pos.ne'] at this
  have hm' : F.mass = Nat.card (P.support Q.S) * (P.L * (w * k)) := by
    let := Fintype.ofFinite P.Row
    rw [← P.mass_fold v.L_pos F 0, tsum_eq_sum (s := (P.support Q.S).toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => P.L * (w * k))]
      · simp [Nat.card_eq_fintype_card]
      · intro r hr
        simp [F, h.fold v hw _ (Set.mem_toFinset.mp hr), v.L_pos.le]
    · intro r hr
      simp [F, P.fold_sum v.L_pos, h.fold_zero w _ (mt Set.mem_toFinset.mpr hr)]
  rw [hm, v.card, Nat.cast_mul] at hm'
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (Nat.cast_ne_zero.mpr v.e_pos.ne'), hm']
  change w * k * _ * _ = _
  ring

theorem fill (full : P.support Q.S = Set.univ) (H : ℝ) :
    Q.highOrd H * k * (P.L / P.e) = H := by
  have : Nonempty P.Row := ⟨P.row h.labels.choose⟩
  apply mul_right_cancel₀ (show (Nat.card P.Row : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simpa [full] using h.area v H

end Sheet

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed
