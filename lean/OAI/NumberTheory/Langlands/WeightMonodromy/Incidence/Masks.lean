module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Vertices
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.Band.Pieces

/-!
# Masks of a mesh

Mass and cost; endpoint, span, shift; enough pieces; and the period sheet.
The latter includes the variant of a disjoint Frobenius marker.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Finset

variable {V A G L ι κ : Type} {W : World V A G} {v : V} {lab : G → L}
  {Q : Meshed L ι} {z : Q.Vert}

theorem uniformLabels_id : UniformLabels (id : G → G) where
  onto := Function.surjective_id
  size l := by simp

theorem mem_part {s g} : (s, g) ∈ Q.part z ↔ s ∈ Q.seg z ∧ g = Q.label z := Iff.rfl

theorem mem_mask {s g} :
    (s, g) ∈ mask lab Q z ↔ s ∈ Q.seg z ∧ lab g = Q.label z := Iff.rfl

theorem mask_mono {Q' : Meshed L κ} {z' : Q'.Vert}
    (h : Q.seg z ≤ Q'.seg z') (h' : Q.label z = Q'.label z') :
    mask lab Q z ≤ mask lab Q' z' := by
  rintro ⟨s, g⟩
  rw [mem_mask, mem_mask, h']
  exact And.imp_left (Seg.mem_mono h)

theorem mem_shift_mask {e : Equiv.Perm G} {f : Equiv.Perm L}
    (h : ∀ g, lab (e g) = f (lab g)) {s g} {t : ℝ} :
    (s, g) ∈ (mask lab Q z).shift t e ↔
      s ∈ (Q.seg z).shift t ∧ lab g = f (Q.label z) := by
  rw [Band.mem_shift, mem_mask, Seg.mem_shift, ← f.injective.eq_iff,
    ← h, Equiv.apply_symm_apply]

theorem mask_shift {Q' : Meshed L κ} {z' : Q'.Vert}
    {e : Equiv.Perm G} {f : Equiv.Perm L} {t : ℝ}
    (h : ∀ g, lab (e g) = f (lab g))
    (hs : Q'.seg z' = (Q.seg z).shift t)
    (hl : Q'.label z' = f (Q.label z)) :
    mask lab Q' z' = (mask lab Q z).shift t e := by
  ext
  rw [mem_shift_mask h, mem_mask, hs, hl]

theorem sup_mask_comap (lab : G → L) (s : Finset Q.Vert) :
    s.sup (mask lab Q) = (s.sup Q.part).comap lab := by ext; simp [mask]

namespace Meshed.Good

variable (hQ : Q.Good)
include hQ

theorem mask_le (z : Q.Vert) :
    mask lab Q z ≤ Q.band.comap lab := by
  rintro ⟨s, g⟩ ⟨hs, hg⟩
  exact ⟨Seg.mem_mono (hQ.seg_le z) hs, hg.symm ▸ Q.label_mem z⟩

theorem disjoint_mask (lab : G → L) {z z' : Q.Vert} (hne : z ≠ z') :
    Disjoint (mask lab Q z) (mask lab Q z') :=
  Band.disjoint_iff.mpr fun s _ h h' =>
    hne <| hQ.unique ⟨s, h.1, h'.1⟩ (h.2.symm.trans h'.2)

theorem sup_mask [Fintype ι] (lab : G → L) :
    univ.sup (mask lab Q) = Q.band.comap lab := by
  refine le_antisymm (Finset.sup_le fun z _ => hQ.mask_le z) ?_
  rintro ⟨s, g⟩ ⟨hs, hg⟩
  obtain ⟨z, hz, hzg⟩ := hQ.cover hs hg
  exact Band.mem_finset_sup.mpr ⟨z, mem_univ _, hz, hzg.symm⟩

end Meshed.Good

namespace UniformLabels

variable (h : UniformLabels lab)
include h

theorem slopes_comap (J : Band L) : (J.comap lab).slopes = J.slopes := by
  ext s
  change (∃ g, (s, lab g) ∈ J) ↔ ∃ l, (s, l) ∈ J
  symm
  exact h.onto.exists

theorem left_mask (hQ : Q.Good) (z : Q.Vert) :
    (mask lab Q z).left = (Q.seg z).lo := by
  rw [mask, Band.left, h.slopes_comap, ← Band.left, Meshed.part]
  exact Band.left_one _ (hQ.seg_pos _)

theorem right_mask (hQ : Q.Good) (z : Q.Vert) :
    (mask lab Q z).right = (Q.seg z).hi := by
  rw [mask, Band.right, h.slopes_comap, ← Band.right, Meshed.part]
  exact Band.right_one _ (hQ.seg_pos _)

theorem span_mask (hQ : Q.Good) (z : Q.Vert) :
    (mask lab Q z).span = (Q.seg z).span := by
  rw [Band.span, h.left_mask hQ, h.right_mask hQ, Seg.span]

theorem mask_ne (hQ : Q.Good) (z : Q.Vert) : mask lab Q z ≠ ⊥ := by
  obtain ⟨g, hg⟩ := h.onto (Q.label z)
  have hm : ((Q.seg z).lo, g) ∈ mask lab Q z := ⟨(hQ.seg_pos z).lo_mem, hg⟩
  exact fun he => (show _ ∈ (⊥ : Band G) from he ▸ hm)

variable [Finite G]

theorem avg (f : L → ℝ) :
    (∑' g, f (lab g)) / Nat.card G = (∑' l, f l) / Nat.card L := by
  classical
  have : Finite L := Finite.of_surjective lab h.onto
  let := Fintype.ofFinite G
  let := Fintype.ofFinite L
  rw [tsum_fintype, tsum_fintype, ← Fintype.sum_fiberwise lab,
    Finset.sum_div, Finset.sum_div (f := f)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : Nonempty G := ⟨(h.onto l).choose⟩
  have : Nonempty L := ⟨l⟩
  rw [div_eq_div_iff (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  have hx (i : {g // lab g = l}) : lab i.val = l := i.property
  simp only [hx, sum_const, card_univ, nsmul_eq_mul]
  rw [← h.size l, Nat.cast_mul, ← Nat.card_eq_fintype_card]
  ring

theorem mass_comap (w : ℝ) (J : Band L) :
    mass w (J.comap lab) = mass w J :=
  congrArg (w * ·) (h.avg (fun l => ∫ s, J.profile 1 s l))

theorem cost_comap (w : ℝ) (J : Band L) :
    cost w (J.comap lab) = cost w J :=
  congrArg (w * ·) (h.avg (fun l => ∫ s, J.profile 1 s l * Real.exp s))

theorem mass_mask (hQ : Q.Good) (w : ℝ) (z : Q.Vert) :
    mass w (mask lab Q z) = Q.breadth w z := by
  rw [mask, h.mass_comap, mass, Meshed.part, Band.mass_one, ← Seg.span,
    max_eq_left (hQ.seg_pos z).span_pos.le, ← mul_div_assoc, Meshed.breadth]

theorem cost_mask (hQ : Q.Good) (w : ℝ) (z : Q.Vert) :
    cost w (mask lab Q z) = Q.cost w z := by
  rw [mask, h.cost_comap, cost, Meshed.part, Band.cost_one, ← Seg.cost,
    max_eq_left (hQ.seg_pos z).cost_pos.le, ← mul_div_assoc, Meshed.cost]

theorem sum_mass_mask [Fintype ι] (hQ : Q.Good) (w : ℝ) :
    ∑ z, mass w (mask lab Q z) = w * Q.horiz := by
  simp_rw [h.mass_mask hQ, hQ.sum_breadth]

theorem mass_sup_mask (hQ : Q.Good) (w : ℝ) (s : Finset Q.Vert) :
    mass w (s.sup (mask lab Q)) = ∑ z ∈ s, Q.breadth w z := by
  simp_rw [← h.mass_mask hQ, mass]
  rw [Band.mass_finset_sup, Finset.sum_div, Finset.mul_sum]
  exact fun _ _ _ _ => hQ.disjoint_mask lab

theorem cost_sup_mask (hQ : Q.Good) (w : ℝ) (s : Finset Q.Vert) :
    cost w (s.sup (mask lab Q)) = ∑ z ∈ s, Q.cost w z := by
  simp_rw [← h.cost_mask hQ, cost]
  rw [Band.cost_finset_sup, Finset.sum_div, Finset.mul_sum]
  exact fun _ _ _ _ => hQ.disjoint_mask lab

end UniformLabels

theorem pieces_sup_mask [Finite ι] (lab : G → L) (s : Finset Q.Vert) :
    (s.sup (mask lab Q)).PiecesLE (Nat.card ι) := by
  classical
  let := Fintype.ofFinite ι
  let f g := {z ∈ s | lab g = Q.label z}
  apply Band.piecesLE_of_intervals f (fun _ z => (Q.seg z).lo) (fun _ z => (Q.seg z).hi)
  · intro g
    have h : Set.InjOn Prod.fst (f g : Set Q.Vert) := by
      intro z hz z' hz' he
      exact Prod.ext he (Subtype.ext (((mem_filter.mp hz).2).symm.trans (mem_filter.mp hz').2))
    rw [← card_image_of_injOn h, Nat.card_eq_fintype_card]
    exact_mod_cast card_le_univ _
  · intro t g
    simp only [Band.mem_finset_sup, mem_mask, f, mem_filter, Set.mem_Ico, Seg.mem]
    exact exists_congr fun _ => by tauto

namespace Meshed.Good

variable [Fintype ι]

/-- Period with a marker: disjoint packets of label-phases, each covered once. -/
theorem sheet (hQ : Q.Good) {k : ℕ}
    (hl : Q.I.span = k * W.L v)
    (hstable : ∀ g, lab ((W.frob v ^ k) g) ∈ Q.S ↔ lab g ∈ Q.S)
    (hd : ∀ j, 0 < j → j < k → ∀ g, lab g ∈ Q.S → lab ((W.frob v ^ j) g) ∉ Q.S) :
    W.Sheet v (mask lab Q) := by
  classical
  let G' g (i : ℤ) := ((W.frob v)⁻¹ ^ i) g
  refine ⟨fun g => if (∃ i, lab (G' g i) ∈ Q.S) then 1 else 0,
    fun g => by dsimp only; split <;> simp, ?_⟩
  intro s g
  let S (i : ℤ) := s + i * W.L v
  have jump {d : ℕ} {i j : ℤ} (he : j - i = d) :
      (W.frob v ^ d) (G' g j) = G' g i := by
    dsimp only [G']
    rw [← Equiv.Perm.mul_apply, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      ← zpow_natCast, ← zpow_add, ← he]
    rw [show j - i + -j = -i by omega]
  have hr : Function.Periodic (fun i => lab (G' g i) ∈ Q.S) k := by
    intro i
    exact propext ((hstable _).symm.trans (by rw [jump (by omega : i + k - i = (k : ℤ))]))
  let Hit (i : ℤ) := S i ∈ Q.I ∧ lab (G' g i) ∈ Q.S
  have hu {i j} (hi : Hit i) (hj : Hit j) : j ≤ i := by
    by_contra! hij
    have hmul : ((j : ℝ) - i) * W.L v < k * W.L v := by
      rw [← hl, Seg.span, sub_mul]
      linarith only [show Q.I.lo ≤ s + i * W.L v from hi.1.1,
        show s + j * W.L v < Q.I.hi from hj.1.2]
    have hL : 0 < W.L v :=
      pos_of_mul_pos_right (hl ▸ hQ.pos.span_pos) (Nat.cast_nonneg k)
    have hsmall : j - i < (k : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hmul hL.le
    apply hd (j - i).toNat (by omega) (by omega) _ hj.2
    rw [jump (by omega : j - i = ((j - i).toNat : ℤ))]
    exact hi.2
  have hzero (z) (j) (hj : ¬Hit j) :
      (mask lab Q z).profile 1 (S j) (G' g j) = 0 := by
    rw [Band.profile_apply, ite_eq_right]
    exact fun h => hj (hQ.mask_le z h)
  dsimp only
  split
  next hy =>
    obtain ⟨i, hi⟩ : ∃ i, Hit i := by
      obtain ⟨i, hi⟩ := hy
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hQ.pos.span_pos (S i) Q.I.lo
      refine ⟨i + n • (k : ℤ), ?_, (hr.zsmul n i).mpr hi⟩
      rw [show S (i + n • (k : ℤ)) = S i + n • Q.I.span by rw [hl]; dsimp [S]; push_cast; ring]
      simpa [Seg.span, Seg.mem] using hn
    have hf (z) :
        ((mask lab Q z).profile 1).fold (W.L v) (W.frob v)⁻¹ s g =
          (mask lab Q z).profile 1 (S i) (G' g i) := by
      apply tsum_eq_single i
      intro j hji
      exact hzero z j (fun hj => hji (le_antisymm (hu hi hj) (hu hj hi)))
    simp_rw [hf, Band.profile_apply]
    obtain ⟨z, hz, he⟩ := hQ.cover hi.1 hi.2
    have hm : (S i, G' g i) ∈ mask lab Q z := ⟨hz, he.symm⟩
    rw [sum_eq_single z, ite_eq_left hm, max_eq_left zero_le_one]
    · intro z' _ hne
      rw [ite_eq_right]
      exact Band.disjoint_iff.mp (hQ.disjoint_mask lab hne.symm) hm
    · exact fun h => (h (mem_univ z)).elim
  next hn =>
    have hz (z) (j) := hzero z j (fun hj => hn ⟨j, hj.2⟩)
    refine Finset.sum_eq_zero fun z _ => ?_
    change ∑' j, (mask lab Q z).profile 1 (S j) (G' g j) = 0
    simp [hz]

theorem sheet_one (hQ : Q.Good) (hl : Q.I.span = W.L v)
    (hstable : ∀ g, lab (W.frob v g) ∈ Q.S ↔ lab g ∈ Q.S) :
    W.Sheet v (mask lab Q) :=
  hQ.sheet (k := 1) (by simpa) (by simpa)
    (fun _ hj hj' => by omega)

end Meshed.Good
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
