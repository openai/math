module

public import OAI.NumberTheory.Langlands.Pt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Clear
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict

/-!
# Wire specialization laws

For an action `D` with well-behaved spectrum, clear specialization
`D.wsp x p` sends a horizontal cut to a clear cut on the same wire.
See `Structured` for the full structure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
  (D : R.wires.SubRightAct G)

/-- Specialize a horizontal cut (`D.sub.mem`) at a nongeneric point. -/
abbrev wsp (x : D.Pt) {X} (p : R.wires.pred X) : R.wires.pred X :=
  (D.sub.stage false).wsp x.toPoint (X := X) p

/-- Descend a horizontal cut to the stage. -/
abbrev descend {X} (p : R.wires.pred X) :=
  (D.sub.stage false).descend (X := X) p

/-- Gap after specializing the cuts at the given point. -/
abbrev wspGap (x : D.Spec) {X} (p q : R.wires.pred X) : ℝ :=
  x.spGap _ (D.descend p) (D.descend q)

/-- Restrict ambient point. -/
abbrev restrictSpec (x : Point R) : D.Spec :=
  x.restrict (D.sub.horiz false).realize.toMap

/-- Laws of wire specialization. -/
structure WspLaws : Prop where
  visible {X} {p : R.wires.pred X} : D.sub.mem p → (R.ofN X).Visible p
  descend_visible {X} {p : R.wires.pred X} : D.sub.mem p →
    ((D.sub.horiz false).bundle X).Visible (D.descend p)
  descend_spec {X} {p : R.wires.pred X} : D.sub.mem p →
    (D.sub.horiz false).realize.cut (D.descend p) = p
  descend_rat {X} {p : R.wires.pred X} : D.sub.mem p → (R.ofN X).Rational p →
    ((D.sub.horiz false).bundle X).Rational (D.descend p)
  clear_mem {X} {p : R.wires.pred X} : (R.ofN X).Clear p → D.sub.mem p
  restrict_gap (x : Point R) {X} {p q : R.wires.pred X} :
    D.sub.mem p → D.sub.mem q →
    D.wspGap (D.restrictSpec x) p q = x.spGap (R.ofN X) p q
  gap_bound (x : D.Spec) {X} {p q : R.wires.pred X} :
    D.sub.mem p → D.sub.mem q → D.wspGap x p q ≤ gap p q
  wsp_gap (x : D.Pt) {X} {p q : R.wires.pred X} :
    D.sub.mem p → D.sub.mem q →
    gap (D.wsp x p) (D.wsp x q) = D.wspGap x.toPoint p q
  wsp_clear (x : D.Pt) {X} {p : R.wires.pred X} :
    D.sub.mem p → (R.ofN X).Clear (D.wsp x p)
  wsp_fixed (x : D.Pt) {X} {p : R.wires.pred X} :
    (R.ofN X).Clear p → D.wsp x p = p
  wsp_rank (x : D.Pt) {X} {p : R.wires.pred X} :
    D.sub.mem p → rk (D.wsp x p) = rk p
  wsp_smul (x : D.Pt) (z : G) {X} {p : R.wires.pred X} :
    D.sub.mem p → D.wsp (z • x) p = D.wsp x (D.eval z p)
  wsp_map (x : D.Pt) {X Y} (f : Mor X Y) {p : R.wires.pred X} :
    D.sub.mem p → R.wires.map f (D.wsp x p) ≤ D.wsp x (R.wires.map f p)
  wsp_left (x : D.Pt) (X : R.N) {Y} {p : R.wires.pred Y} : D.sub.mem p →
    D.wsp x (X := X ⊗ₒ Y) ((tLeft (R.ofN X).gen).sub p) =
      (tLeft (R.ofN X).gen).sub (D.wsp x p)
  wsp_right (x : D.Pt) (Y : R.N) {X} {p : R.wires.pred X} : D.sub.mem p →
    D.wsp x (X := X ⊗ₒ Y) ((tRight (R.ofN Y).gen).sub p) =
      (tRight (R.ofN Y).gen).sub (D.wsp x p)
  gap_ext {x y : D.Spec} :
    (∀ ⦃X⦄ ⦃p q : R.wires.pred X⦄, D.sub.mem p → D.sub.mem q →
      D.wspGap x p q = D.wspGap y p q) → x = y


namespace WspLaws
variable {D} (h : D.WspLaws) {X} {p q : R.wires.pred X}

include h

theorem wsp_gap_le (x : D.Pt) (hp : D.sub.mem p) (hq : D.sub.mem q) :
    gap (D.wsp x p) (D.wsp x q) ≤ gap p q :=
  (h.wsp_gap x hp hq).trans_le (h.gap_bound _ hp hq)

theorem wsp_dist_le (x : D.Pt) (hp : D.sub.mem p) (hq : D.sub.mem q) :
    dist (D.wsp x p) (D.wsp x q) ≤ dist p q :=
  add_le_add (h.wsp_gap_le x hp hq) (h.wsp_gap_le x hq hp)

theorem wsp_mono (x : D.Pt) (hp : D.sub.mem p) (hq : D.sub.mem q) (le : p ≤ q) :
    D.wsp x p ≤ D.wsp x q :=
  gap_eq_zero.mp (le_antisymm ((h.wsp_gap_le x hp hq).trans_eq (gap_eq_zero.mpr le))
    (gap_nonneg ..))

theorem wsp_mem (x : D.Pt) (hp : D.sub.mem p) : D.sub.mem (D.wsp x p) :=
  h.clear_mem (h.wsp_clear x hp)

theorem wsp_ext {x y : D.Pt} (e : ∀ ⦃X⦄ ⦃p : R.wires.pred X⦄, D.sub.mem p →
    D.wsp x p = D.wsp y p) : x = y :=
  Pt.injective (h.gap_ext fun _ _ _ hp hq =>
    by rw [← h.wsp_gap x hp hq, ← h.wsp_gap y hp hq, e hp, e hq])

theorem continuous_wspGap (hp : D.sub.mem p) (hq : D.sub.mem q) :
    Continuous (fun x => D.wspGap x p q) :=
  Point.continuous_spGap_point (h.descend_visible hp) (h.descend_visible hq)

theorem continuous_wsp (hp : D.sub.mem p) :
    Continuous (fun x => D.wsp x p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have c : Continuous (fun y => dist (D.wsp y p) (D.wsp x p)) := by
    let q := D.wsp x p
    have hq : D.sub.mem q := h.wsp_mem x hp
    refine (((h.continuous_wspGap hp hq).add (h.continuous_wspGap hq hp)).comp
      Pt.continuous_toPoint).congr ?_
    intro y
    simp only [Pi.add_apply, Function.comp_apply, ← h.wsp_gap y hp hq, ← h.wsp_gap y hq hp]
    rw [h.wsp_fixed y (p := q) (h.wsp_clear x hp)]
    rfl
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa using c.tendsto x)

end WspLaws
end OAI.NumberTheory.Langlands.WireSys.SubRightAct
