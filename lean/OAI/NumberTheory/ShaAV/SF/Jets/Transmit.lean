module

public import OAI.NumberTheory.ShaAV.SF.Jets.Table

/-!
# Forward matrices over the coefficient field

API for centers and transfers after replication.
Analogous to `ShaFiniteness.Jets.Forward`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Filter

variable {u : ParamV} {K : Amb}

theorem Cost.tag {ι : Type} {M : Matrix ι ι K} {N : Matrix ι ι ℂ} {c : ℝ}
    (h : Cost N c) (hc : Copy M N) : Tag M c := by
  rw [← hc.map_eq] at h; exact h

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}
    {M : Matrix ι ι (PowerSeries ℂ)} {c : ℝ}

/-- Graded bound on a finite probe. -/
lemma SeriesCost.probe (h : SeriesCost j M c) (k : ℕ) :
    ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
      ∀ w x y, w.v (Jet.press k M x y) ≤
        Real.exp (((j : ℝ) + y.2.val - x.2.val) * f w) := by
  obtain ⟨f,hf,h0,hc,h⟩ := h
  refine ⟨f,hf,h0,hc,fun w x y => ?_⟩
  rw [Jet.press_coeff]
  split
  · simpa [Nat.cast_sub ‹x.2 ≤ y.2›, ← add_sub_assoc] using
      h w x.1 y.1 (y.2.val - x.2.val)
  · simp [Real.exp_nonneg]

lemma SeriesCost.probe_cost (h : SeriesCost j M c) (k : ℕ) :
    Cost (Jet.press k M) (((j : ℝ) + k) * c) := by
  have hjk : 0 ≤ (j : ℝ) + k := by positivity
  obtain ⟨f,hf,h0,hc,h⟩ := h.probe k
  refine ⟨_,hf.const_mul _,fun w => mul_nonneg hjk (h0 w), ?_,fun w x y => ?_⟩
  · rw [asum_const_mul]
    gcongr
  · apply (h w x y).trans
    have hy : (y.2.val : ℝ) ≤ k := by exact_mod_cast y.2.isLt.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (h0 w)

end

variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K} {d j : ℕ} [NeZero d]

namespace Table

variable (T : Table A d) {z : A.Zone}

lemma zero : T.Site 0 := T.tor_zero ▸ T.site_tor 0

abbrev Running (j : ℕ) := Static j (T.packet j)

lemma runs : ∀ᶠ j in atTop, T.Running j := T.solid.static

namespace Running
variable {T} (h : T.Running j) (hz : T.Site z)
include h hz

lemma stem_copy : Copy (T.stem z j) ((T.packet j).center z) :=
  copy_of_mem fun x y => by
    rw [← h.center _ hz T.still, ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact h.based _ hz ..

lemma center_unit : IsUnit ((T.packet j).center z) := by
  obtain ⟨v⟩ : Nonempty (FinEmb K A.p) := inferInstance
  obtain ⟨e,-⟩ := extendFinite v
  have h := (h.gl _ hz A.p (.inl rfl) e).det
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro he
  simp [he] at h

lemma stem_unit : IsUnit (T.stem z j) := (h.stem_copy hz).unit (h.center_unit hz)

omit hz in
lemma stem_zero : T.stem 0 j = 1 := by
  have hc := h.stem_copy T.zero
  rw [h.identity] at hc
  exact hc.unique Copy.one

variable (a : T.Path) (k : ℕ)

lemma forward_copy : Copy (T.forward z a j k) ((T.packet j).forward z a k) :=
  copy_of_mem fun x y => by
    rw [Pack.forward, Jet.press_coeff]
    split
    · exact h.based _ hz ..
    · exact zero_mem _

lemma eval_unit : IsUnit ((T.packet j).eval z a) := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
    RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
  rw [show PowerSeries.constantCoeff.mapMatrix _ = _ from Matrix.ext (h.center _ hz a)]
  exact h.center_unit hz

lemma forward_unit : IsUnit (T.forward z a j k) :=
  (h.forward_copy hz a k).unit ((h.eval_unit hz a).map (Jet.press k))

lemma forward_tri (x y) (hne : T.forward z a j k x y ≠ 0) : x.2 ≤ y.2 := by
  by_contra hx
  apply hne
  apply Subtype.ext
  rw [h.forward_copy hz _ _ _ _, Pack.forward, Jet.press_coeff, if_neg hx]
  rfl

lemma forward_still (x y) :
    T.forward z T.still j k x y = if x.2 = y.2 then T.stem z j x.1 y.1 else 0 := by
  apply Subtype.ext
  rw [h.forward_copy hz _ _ _ _, Pack.forward, Jet.press_coeff, h.still _ hz,
    PowerSeries.coeff_C, ← h.stem_copy hz _ _]
  split_ifs <;> first | rfl | omega

omit hz in
lemma stem_tag {M : Type} (S : SwitchV A M) (i : u.Index) (hi : u.lvl i = d) (σ) :
    Tag (T.stem (S.z i σ) j) (j * charge u i) :=
  (h.price S i hi σ).tag (h.stem_copy (T.site_z S i hi σ))

end Running

lemma forward_tag (hz : T.Site z) (a : T.Path) :
    ∃ c : ℝ, ∀ᶠ j in atTop, ∀ k, Tag (T.forward z a j k) (((j : ℝ) + k) * c) := by
  obtain ⟨c,h⟩ := T.solid.growth z hz a
  use c
  filter_upwards [T.runs,h] with j hj h k
  exact (h.probe_cost k).tag (hj.forward_copy hz a k)

end Table
end OAI.NumberTheory.ShaFiniteness.Jets.Raw
