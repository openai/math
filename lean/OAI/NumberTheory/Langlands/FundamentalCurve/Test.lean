module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Tests, order and topology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

namespace PointTest

variable (t : PointTest R) {a : R.C → ℝ} {c : ℝ}

theorem via_eq : t.via a = rkArrow a t.f / a t.tgt.obj := rfl

theorem via_nonneg (r : IsReading a) : 0 ≤ t.via a :=
  div_nonneg (r.rk_nonneg t.f) (r.nonneg _)

theorem via_le_one (r : IsReading a) : t.via a ≤ 1 :=
  div_le_one_of_le₀ (r.rk_le_tgt t.f) (r.nonneg _)

theorem rk_eq (r : IsReading a) :
    rkArrow a t.f = t.via a * a t.tgt.obj := by
  rw [via_eq]
  rcases (r.nonneg t.tgt.obj).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact le_antisymm ((r.rk_le_tgt t.f).trans_eq h.symm) (r.rk_nonneg _)
  · exact (div_mul_cancel₀ _ h.ne').symm

theorem coker_eq {Z : R.C} {g : Mor t.tgt.obj Z} (r : IsReading a)
    (h : ExactA t.f g) (hg : g.Epic) :
    a Z = (1 - t.via a) * a t.tgt.obj := by
  rw [sub_mul, one_mul, ← t.rk_eq r]
  exact eq_sub_of_add_eq' (r.rk_add h hg)

variable (x : Point R)

theorem nonneg : 0 ≤ t.resp x := t.via_nonneg x.read
theorem le_one : t.resp x ≤ 1 := t.via_le_one x.read

theorem arrow_eq : x.arrow t.f = t.resp x * R.rk t.tgt.obj :=
  (t.rk_eq x.read).trans (congrArg _ (x.apply_bundle _))

theorem point_coker {Z : R.C} {g : Mor t.tgt.obj Z} (h : ExactA t.f g) (hg : g.Epic) :
    x Z = (1 - t.resp x) * R.rk t.tgt.obj :=
  (t.coker_eq x.read h hg).trans (congrArg _ (x.apply_bundle _))

theorem quot : x t.f.range.quot = (1 - t.resp x) * R.rk t.tgt.obj :=
  t.point_coker x t.f.exact_range t.f.range.proj_epic

theorem antitone : Antitone t.resp := by
  intro x y h
  rw [resp_eq, resp_eq, Point.arrow, Point.arrow, x.apply_bundle, y.apply_bundle]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (h _) _) t.pos.le

/-- Any coherent object has a test presentation. -/
theorem exists_short (X : R.C) :
    ∃ (s : PointTest R) (g : Mor s.tgt.obj X), ShortExactA s.f g := by
  obtain ⟨Y, p, hY, hp⟩ := R.cover' X
  have : IsBundle Y := ⟨hY⟩
  let Z := bip Y (tUnit R.C)
  let g : Mor Z X := bip.fst ≫ₐ p
  refine ⟨⟨Bundle.of g.ker.obj, Bundle.of Z, g.ker.incl, ?_⟩, g,
    g.ker.incl_monic, g.exact_ker, (bip.short_inr ..).epic.seq hp⟩
  change 0 < R.rk (bip Y _)
  rw [R.rk_bip, R.rk_unit]
  exact add_pos_of_nonneg_of_pos (R.rk_nonneg _) zero_lt_one

end PointTest

namespace Point

variable {x y : Point R}

theorem le_iff_resp : x ≤ y ↔ ∀ t : PointTest R, t.resp y ≤ t.resp x := by
  refine ⟨fun h t => t.antitone h, fun h Z => ?_⟩
  obtain ⟨t,g,e⟩ := PointTest.exists_short Z
  rw [t.point_coker x e.exact e.epic, t.point_coker y e.exact e.epic]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (h t) _) t.pos.le

theorem exists_resp_lt (h : ¬ x ≤ y) : ∃ t : PointTest R, t.resp x < t.resp y := by
  simpa only [le_iff_resp, not_forall, not_le] using h

theorem continuous_iff_resp {A : Type*} [TopologicalSpace A] {f : A → Point R} :
    Continuous f ↔ ∀ t : PointTest R, Continuous (fun a => t.resp (f a)) := by
  refine ⟨fun h t => t.continuous_resp.comp h, fun h => continuous_iff.mpr fun Z => ?_⟩
  obtain ⟨t,g,e⟩ := PointTest.exists_short Z
  simp_rw [fun x => t.point_coker x e.exact e.epic]
  exact (continuous_const.sub (h t)).mul continuous_const

end Point

end OAI.NumberTheory.Langlands.FundamentalCurve
