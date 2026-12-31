module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections

/-!
# Length readings on actual arithmetic lattices

For P4 pressure. Specialize to place `B.prime p`, rank-one row.
For scalar-bounded points:
* `actual` returns the actual lattice (inverse to `pt`);
* `ticket x y` is the quotient measuring `D(x,y)`;
* `gap_ticket`, `eval_ticket`: lengths, even at each evaluation;
* `window`: can also see this quotient in the finite window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LatticeReceipt

open ArithmeticIntersections Arith Place
open scoped Ac

variable {R : Arith} {v : R.Place} {A : Row R.B}
variable [LMS.CompletionTheory.{0}]

/-- Actual lattice of a scalar-bounded point; 0 if unavailable. -/
def actual (x : v.system A) : v.Lat A.bdl :=
  open Classical in
    if h : ∃ a : v.Lat A.bdl, a.pt = x then h.choose else 0

theorem actual_pt (a : v.Lat A.bdl) : actual a.pt = a := by
  have h : ∃ b : v.Lat A.bdl, b.pt = a.pt := ⟨a, rfl⟩
  rw [actual, dite_eq_left h]
  exact Lat.pt_injective h.choose_spec

variable {x y : v.system A}

theorem pt_actual [Complete R] (hx : IsScalarBound 0 x) :
    (actual x).pt = x := by
  obtain ⟨a, rfl⟩ := (exists_pt_iff x).mpr hx
  rw [actual_pt]

/-- The quotient for measuring excess. -/
def ticket (x y : v.system A) : R.C := (actual y).difference (actual x ⊔ actual y)

theorem edge (x y : v.system A) :
    (actual y).Edge (actual x ⊔ actual y) (ticket x y) :=
  Lat.edge_difference le_sup_right

theorem local_ticket (x y : v.system A) : v.IsLocal (ticket x y) :=
  (edge x y).isLocal

theorem short_ticket (x y : v.system A) :
    ∃ p : Mor (actual x ⊔ actual y).form.rep.obj (ticket x y),
      ShortExactA (Form.toUpper (edge x y).form.le) p :=
  (edge x y).form.imp fun _ h => h.short

theorem gap_ticket [Complete R] (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    gap x y = v.len (ticket x y) / A.dim :=
  calc
    _ = gap (actual x).pt (actual y).pt := by rw [pt_actual hx, pt_actual hy]
    _ = _ := by rw [Lat.gap_pt, gap_eq, (edge x y).rank_sub]

theorem eval_ticket [Complete R] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) (e : v.Eval) :
    gap (v.sections.rep x e) (v.sections.rep y e) = e.len (ticket x y) / A.dim :=
  calc
    _ = gap (e.pt (actual x)) (e.pt (actual y)) := by
      rw [← Lat.rep_pt, ← Lat.rep_pt, pt_actual hx, pt_actual hy]
    _ = _ := by
      rw [gap_eq, ← Eval.pt_sup, Eval.rank_pt, Eval.rank_pt, ← sub_div, e.value_sub (edge x y)]

section Window

omit [LMS.CompletionTheory.{0}] in
private theorem windowEdge {a b : ℝ} {B : R.Bundle} {U V : Sb (v.reduce a b B.obj)}
    (h : U ≤ V) :
    (v.grow a b B U).Edge (v.grow a b B V) (U.proj.push V).obj := by
  apply Form.Edge.of_image (B.shift v b)
    (show v.grow a b B U ≤ v.grow a b B V from (v.grow_le_grow ..).mpr h)
    (Lat.le_scalarLat_iff.mp (v.grow_upper a b B V))
    (v.proj a b B.obj ≫ₐ U.proj)
    (U.proj.push V).incl_monic
  · change Mor.push _ ((v.grow a b B V).part b) = _
    rw [Sb.range_incl, Mor.seq_push, part_grow, (v.proj_epic a b _).push_pull]
  · change Mor.ker _ ⊓ (v.grow a b B V).part b = (v.grow a b B U).part b
    rw [part_grow, part_grow, Mor.ker_seq, Sb.ker_proj]
    exact inf_eq_left.mpr (Mor.pull_mono _ h)

/-- Read the quotient in any scalar window containing both endpoints
(the lower endpoint of the quotient is `y`, upper is `x ⊔ y`). -/
theorem window [Complete R]
    (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y)
    {a b : ℝ} (lo : BT.shift 0 a ≤ y) (hi : x ⊔ y ≤ BT.shift 0 b) :
    ∃ U V : Sb (v.reduce a b A.bdl.obj), U ≤ V ∧
      v.grow a b A.bdl U = actual y ∧
      v.grow a b A.bdl V = actual x ⊔ actual y ∧
      Nonempty (IsoA (ticket x y) (U.proj.push V).obj) := by
  have h : v.scalarLat A.bdl (min a b) ≤ actual y := by
    refine (Lat.scalar_mono (min_le_left ..)).trans ?_
    rwa [← Lat.pt_le, Lat.pt_scalarLat, pt_actual hy]
  have k : actual x ⊔ actual y ≤ v.scalarLat A.bdl b := by
    rwa [← Lat.pt_le, Lat.pt_scalarLat, Lat.pt_sup, pt_actual hx, pt_actual hy]
  obtain ⟨U, hu⟩ := (v.growEquiv a b A.bdl).surjective ⟨_, h, le_sup_right.trans k⟩
  obtain ⟨V, hv⟩ := (v.growEquiv a b A.bdl).surjective ⟨_, h.trans le_sup_right, k⟩
  have hu' : v.grow a b A.bdl U = actual y := congrArg Subtype.val hu
  have hv' : v.grow a b A.bdl V = actual x ⊔ actual y := congrArg Subtype.val hv
  have huv : U ≤ V := (v.grow_le_grow a b A.bdl U V).mp (by rw [hu', hv']; exact le_sup_right)
  have H := windowEdge (B := A.bdl) huv
  rw [hu', hv'] at H
  exact ⟨U, V, huv, hu', hv', (edge x y).unique H⟩

end Window

/-- Eval compatibility even for starting states just Good, not actual lattices.
Used for the shift-and-clip formula for tails. -/
theorem eval_slice [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    (hx : v.sections.Good x) (e : v.Eval) (a b : ℝ) :
    v.sections.rep (BT.shift 0 a ⊔ (BT.shift x b ⊓ 0)) e =
      BT.shift 0 a ⊔ (BT.shift (v.sections.rep x e) b ⊓ 0) := by
  have hz := v.sections.good_zero A
  rw [(hz.shift a).rep_sup ((hx.shift b).inf hz), hz.rep_shift, (hx.shift b).rep_inf hz,
    hx.rep_shift, v.sections.rep_zero_exact]

end OAI.NumberTheory.Langlands.LatticeModifications.LatticeReceipt
