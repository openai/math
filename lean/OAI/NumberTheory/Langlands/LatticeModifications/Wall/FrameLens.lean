module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Compass

/-!
# Depth sweep restricted to roots
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set

open MulOpposite

variable {R : Roster}

namespace Setting.Compass

variable {A : Setting R}

/-- Select one root per level orbit meeting U (for U level-invariant). -/
def roots (c : A.Compass) (U : Set A.plaques.Stone) := {l ∈ U | c.aim l = 1}

lemma north_roots (c : A.Compass) {U} (hu : Plaques.Fixed R.JBox U)
    {l : A.plaques.Stone} (hl : l ∈ U) : c.north l ∈ c.roots U :=
  ⟨(Set.ext_iff.mp (hu _ (R.JBox.inv_mem (c.mem l))) l).mpr hl, c.aim_north l⟩

end Setting.Compass

variable {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {L : Type*} [MulAction R.JAllᵐᵒᵖ L]

/-- Marked depth toll. Z is a set of roots (e.g. `c.roots U`). -/
def lens (W : ℝ → Set C.Strings) (Z : Set L) (D : ℝ) (x : C.Strings) (l : L) :=
  sSup (insert 0 {d | 0 < d ∧ d ≤ D ∧ ∃ j : R.JAll, op j • l ∈ Z ∧ j⁻¹ • x ∈ W d})

variable {W : ℝ → Set C.Strings} {Z : Set L} {D r : ℝ} {x : C.Strings} {l : L}

lemma lens_le_iff :
    lens W Z D x l ≤ r ↔ 0 ≤ r ∧
      ∀ d, 0 < d → d ≤ D → ∀ j : R.JAll, op j • l ∈ Z → j⁻¹ • x ∈ W d → d ≤ r := by
  unfold lens
  rw [csSup_le_iff]
  · simp
  · refine ⟨max 0 D, ?_⟩
    rintro _ (rfl|⟨_,h,_⟩)
    · exact le_max_left _ _
    · exact h.trans (le_max_right _ _)
  · exact ⟨0,mem_insert _ _⟩

lemma lens_nonneg : 0 ≤ lens W Z D x l := (lens_le_iff.mp le_rfl).1

lemma le_lens (h : 0 < r) (hD : r ≤ D) (j : R.JAll) (hl : op j • l ∈ Z)
    (hx : j⁻¹ • x ∈ W r) : r ≤ lens W Z D x l :=
  (lens_le_iff.mp le_rfl).2 _ h hD j hl hx

lemma lens_le (h : 0 ≤ D) : lens W Z D x l ≤ D :=
  lens_le_iff.mpr ⟨h, fun _ _ hD _ _ _ => hD⟩

lemma lens_lt_witness (hr : 0 ≤ r) (h : r < lens W Z D x l) :
    ∃ d, r < d ∧ d ≤ D ∧ ∃ j : R.JAll, op j • l ∈ Z ∧ j⁻¹ • x ∈ W d := by
  by_contra he
  exact h.not_ge (lens_le_iff.mpr ⟨hr, fun d _ hD j hl hx =>
    le_of_not_gt (fun gt => he ⟨d,gt,hD,j,hl,hx⟩)⟩)

lemma lens_mono {W' : ℝ → Set C.Strings} {Z' : Set L} {D' : ℝ}
    (hW : ∀ d, 0 < d → W d ⊆ W' d) (hZ : Z ⊆ Z') (hD : D ≤ D') :
    lens W Z D x l ≤ lens W' Z' D' x l :=
  lens_le_iff.mpr ⟨lens_nonneg, fun d h k j hl hx =>
    le_lens h (k.trans hD) j (hZ hl) (hW d h hx)⟩

lemma lens_mono_cap {D' : ℝ} (hD : D ≤ D') : lens W Z D x l ≤ lens W Z D' x l :=
  lens_mono (fun _ _ => subset_rfl) subset_rfl hD

lemma lens_min (hW : AntitoneOn W (Ioi 0)) (hr : 0 ≤ r) (hD : r ≤ D) :
    lens W Z r x l = min r (lens W Z D x l) := by
  refine le_antisymm (le_min (lens_le hr) (lens_mono_cap hD)) ?_
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨d,hd,-,j,hj,hx⟩ := lens_lt_witness lens_nonneg h₂
  have gt := lt_min h₁ hd
  have pos := lens_nonneg.trans_lt gt
  exact gt.not_ge (le_lens pos (min_le_left ..) j hj
    (hW pos (pos.trans_le (min_le_right ..)) (min_le_right ..) hx))

variable {L' : Type*} [MulAction R.JAllᵐᵒᵖ L']

lemma lens_transport_le {l' : L'} {Z' : Set L'}
    (h : ∀ j : R.JAll, op j • l ∈ Z → op j • l' ∈ Z') :
    lens W Z D x l ≤ lens W Z' D x l' :=
  lens_le_iff.mpr ⟨lens_nonneg, fun _ hd k j hl hx => le_lens hd k j (h j hl) hx⟩

lemma lens_transport {l' : L'} {Z' : Set L'}
    (h : ∀ j : R.JAll, op j • l ∈ Z ↔ op j • l' ∈ Z') :
    lens W Z D x l = lens W Z' D x l' :=
  le_antisymm (lens_transport_le fun j => (h j).mp) (lens_transport_le fun j => (h j).mpr)

lemma lens_smul (W : ℝ → Set C.Strings) (Z : Set L) (D : ℝ) (x : C.Strings) (l : L) (g : R.JAll) :
    lens W Z D x (op g • l) = lens W Z D (g • x) l := by
  apply le_antisymm
  · refine lens_le_iff.mpr ⟨lens_nonneg, fun _ hd k j hl hx => le_lens hd k (g*j) ?_ ?_⟩
    · rwa [op_mul,mul_smul]
    · rwa [mul_inv_rev,mul_smul,inv_smul_smul]
  · refine lens_le_iff.mpr ⟨lens_nonneg, fun _ hd k j hl hx => le_lens hd k (g⁻¹*j) ?_ ?_⟩
    · rwa [← mul_smul,← op_mul,mul_inv_cancel_left]
    · rwa [mul_inv_rev,mul_smul,inv_inv]

/-- For a level-invariant family of tubes no rooting is needed.
Useful in comparing marked/unmarked tolls. -/
lemma lens_roots {A : Setting R} (c : A.Compass) {U : Set A.plaques.Stone}
    (hU : Plaques.Fixed R.JBox U)
    (hW : ∀ d, 0 < d → ∀ g ∈ R.JBox, MapsTo (g • ·) (W d) (W d))
    (l : A.plaques.Stone) :
    lens W (c.roots U) D x l = lens W U D x l := by
  apply le_antisymm
  · exact lens_transport_le (fun _ h => h.1)
  · refine lens_le_iff.mpr ⟨lens_nonneg, ?_⟩
    intro d hd k j hl hx
    refine le_lens hd k (j * (c.aim (op j • l))⁻¹) ?_ ?_
    · rw [op_mul,mul_smul]
      exact c.north_roots hU hl
    · rw [mul_inv_rev,inv_inv,mul_smul]
      exact hW d hd _ (c.mem _) hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
