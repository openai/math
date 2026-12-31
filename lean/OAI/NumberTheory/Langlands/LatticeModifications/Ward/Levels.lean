module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Ward

/-! # Manipulating fees on a ward -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ward

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
  {M : Farm O} {X : Type*} {w : Ward M X} {D : Set X}

@[simp]
lemma polar_zero (w : Ward M X) : w.polar 0 = w.L := by simp [polar]

/-- Lower by a scalar in physical units. -/
noncomputable def dip (w : Ward M X) (t : ℝ) (d : VDivR M.param) : VDivR M.param :=
  d - (t/w.depth) • VDivR.scalar _

@[simp]
lemma polar_dip (w : Ward M X) (t d) : w.polar (w.dip t d) = w.polar d := by
  simp [polar, dip]

variable [TopologicalSpace X]
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface X A}

namespace Ready
variable (h : w.Ready D) {x : X}

include h

noncomputable def line (hx : x ∈ D) : VDivR M.param →ₗ[ℝ] ℝ where
  toFun d := w.fee d x
  map_add' d e := h.add d e x hx
  map_smul' t d := h.smul t d x hx

lemma line_apply (hx : x ∈ D) (d) : h.line hx d = w.fee d x := rfl

lemma zero (hx : x ∈ D) : w.fee 0 x = 0 := map_zero (h.line hx)
lemma neg (hx : x ∈ D) (d) : w.fee (-d) x = -w.fee d x := map_neg (h.line hx) d
lemma sub (hx : x ∈ D) (d e) : w.fee (d-e) x = w.fee d x - w.fee e x := map_sub (h.line hx) d e

lemma dip (hx : x ∈ D) (t d) : w.fee (w.dip t d) x = w.fee d x - t := by
  rw [Ward.dip,h.sub hx,h.smul _ _ x hx,h.scalar x hx]
  field_simp [h.depth_pos.ne']


lemma forms (r : P.Rich D) (d) : P.Forms (w.tab P D d) D (w.fee d) :=
  r.forms (h.soft d)

lemma tab_zero (P : Surface X A) : w.tab P D 0 = ⊥ :=
  P.env_free fun _ hx => (h.zero hx).le

lemma tab_dip (r : P.Rich D) {t} (ht : 0 ≤ t) (d) :
    w.tab P D (w.dip t d) = lower t (w.tab P D d) := by
  exact ((h.forms r _).congr fun _ hx => h.dip hx t d).eq ((h.forms r _).lower ht)

lemma exists_lower (r : P.Rich D) (d e) :
    ∃ t, lower t (w.tab P D d) ≤ w.tab P D e := by
  obtain ⟨t,ht⟩ := (h.soft d).above
  exact ⟨max t 0, ((h.forms r _).lower (le_max_right t 0)).le (P.covers_free fun x hx =>
    sub_nonpos.mpr ((ht x hx).trans (le_max_left ..)))⟩

end Ready

lemma Upper.tab_forms (h : w.Upper P D) (d) : P.Forms (w.tab P D d) D (w.fee d) :=
  h.forms h.rich _

end OAI.NumberTheory.Langlands.LatticeModifications.Ward
