module

public import OAI.NumberTheory.Langlands.Portrait
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.CellOps

/-!
# Change of portrait on the same generic cut

On every window, if two lattices both sit inside a target lattice,
the window defect between images of a generic cut is bounded by
the d₁-gap between the *restrictions* to that cut.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Portrait

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
open LForm.Cell
universe u
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {P Q : FG C} {L : LForm P} {A B E : FB C} {x y z : L.Cell}
  (a : Portrait x A) (b : Portrait y B) (e : Portrait z E)

include a b in
lemma joinable : ∃ D, Nonempty (Portrait (x ⊔ y) D) := by
  refine exists_iff.mpr ⟨a.form ⊔ b.form, ?_⟩
  rw [← Finish.sup_mk, a.mk_form, b.mk_form]
  rfl

/-- Window range defect. -/
lemma room_defect (ha : x ≤ z) (hb : y ≤ z) {H : ℝ} (hH : 0 ≤ H) :
    gap (((win H).map (a.inc e ha)).range) (((win H).map (b.inc e hb)).range) ≤ gap x y := by
  obtain ⟨_,⟨d⟩⟩ := a.joinable b
  rw [gap_eq, ← a.sup_range b d e]
  have key : gap (x ⊔ y) y = gap x y := by simp [gap_eq]
  rw [← key]
  change (len C).rk ((win H).map (d.inc e (sup_le ha hb))) -
    (len C).rk ((win H).map (b.inc e hb)) ≤ _
  rw [rk_inc _ _ _ hH, rk_inc _ _ _ hH, sub_le_iff_le_add]
  exact gap_triangle _ _ _

variable {i : Mor Q P} (hi : i.Monic)

include a in
lemma stripable : ∃ D, Nonempty (Portrait (restrict hi x) D) := by
  refine exists_iff.mpr ⟨a.form.restrict hi, ?_⟩
  rw [← CForm.restrict_mk, a.mk_form]
  rfl

variable {D : FB C} {hi} (d : Portrait (restrict hi x) D)

def strip : Mor D A :=
  d.lift a (CForm.integral_restrict_self hi x.val)

lemma gen_strip :
    (gen C).map (a.strip d) ≫ₐ a.iso.hom = d.iso.hom ≫ₐ i :=
  d.gen_lift a _

lemma strict_strip : (a.strip d).StrictMono := by
  have p : d.form = a.form.restrict hi := by
    apply Finish.isometry_mk.injective
    rw [d.mk_form, val_restrict, ← CForm.restrict_mk, a.mk_form]
  have r : d.form.Res a.form i := (LForm.restrict_eq_iff ..).mp p.symm
  exact r.strictMono hi d.chart a.chart

lemma range_strip :
    ((gen C).map (a.strip d)).range = a.iso.inv.push i.range := by
  conv_rhs => rw [← d.iso.hom_epic.range_seq i]
  rw [← gen_strip a d, ← Mor.range_seq, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]


lemma thru_strip {F : FB C} (f : Portrait (restrict hi z) F) (h : x ≤ z) :
    a.strip d ≫ₐ a.inc e h = d.inc f (mono_restrict hi h) ≫ₐ e.strip f := by
  have s := (CForm.integral_restrict_self hi x.val).seq ((CForm.integral_aid ..).mpr h)
  rw [Mor.seq_aid] at s
  trans d.lift e s
  · erw [eq_comm, lift_eq, AF.map_seq, Mor.seq_assoc, gen_inc, gen_strip]
  · erw [lift_eq, AF.map_seq, Mor.seq_assoc, gen_strip, ← Mor.seq_assoc, gen_inc]

/-- Window reduction of a generic coupon. -/
def patch (H : ℝ) (s : Sb P) : Sb (win H A) :=
  genRed H (a.iso.inv.push s)

lemma patch_range (H : ℝ) :
    a.patch H i.range = ((win H).map (a.strip d)).range := by
  rw [patch, ← range_strip a d, genRed_range (a.strict_strip d) H]

/-- Window image in a larger lattice. -/
def carried (ha : x ≤ z) (H : ℝ) (s : Sb P) : Sb (win H E) :=
  ((win H).map (a.inc e ha)).push (a.patch H s)

lemma carried_range (ha : x ≤ z) (H : ℝ)
    {F : FB C} (f : Portrait (restrict hi z) F) :
    a.carried e ha H i.range = ((win H).map (e.strip f)).push
      (((win H).map (d.inc f (mono_restrict hi ha))).range) := by
  rw [carried, patch_range a d, ← Mor.range_seq, ← AF.map_seq, thru_strip a e d f,
    AF.map_seq, Mor.range_seq]

lemma carried_gap (ha : x ≤ z) (hb : y ≤ z) {H : ℝ} (hH : 0 ≤ H) (s : Sb P) :
    gap (a.carried e ha H s) (b.carried e hb H s) ≤
        gap (restrict s.incl_monic x) (restrict s.incl_monic y) := by
  obtain ⟨_,⟨d⟩⟩ := a.stripable s.incl_monic
  obtain ⟨_,⟨d'⟩⟩ := b.stripable s.incl_monic
  obtain ⟨_,⟨f⟩⟩ := e.stripable s.incl_monic
  conv_lhs => rw [← s.range_incl, carried_range a e d _ _ f, carried_range b e d' _ _ f]
  exact (Mor.gap_push ..).trans (room_defect _ _ _ _ _ hH)

@[simp] lemma patch_move (H t : ℝ) (s : Sb P) :
    (a.shift t).patch H s = a.patch H s := by
  have h : (a.shift t).iso.inv = (tauIso t P).hom ≫ₐ a.iso.inv := rfl
  rw [patch, patch, h, Mor.seq_push, ← s.range_incl, ← Mor.range_seq,
    ← tauIso_nat, (tauIso t _).hom_epic.range_seq]

lemma carry_fee (ha : x ≤ z) {t : ℝ} (ht : 0 ≤ t) (h : BT.shift x (-t) ≤ z) (H : ℝ)
    (s : Sb P) :
    (tau t (win H E)).push (a.carried e ha H s) =
      (a.shift (-t)).carried e h H s := by
  have k : (a.shift (-t)).inc e h = a.inc e ha ≫ₐ tau t E := by
    rw [inc_eq, AF.map_seq, gen_tau, Mor.seq_assoc, tau_nat,
      ← Mor.seq_assoc, gen_inc, shift_hom, tauIso_inv (neg_nonpos.mpr ht), neg_neg]
  rw [carried, carried, k, AF.map_seq, patch_move, Mor.seq_push]
  rfl


theorem fee_gap (ha : x ≤ z) (hb : y ≤ z) {H u v : ℝ}
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hv : 0 ≤ v) (s : Sb P) :
    gap ((tau u _).push (a.carried e ha H s)) ((tau v _).push (b.carried e hb H s)) ≤
        gap (restrict s.incl_monic x) (BT.shift (restrict s.incl_monic y) (u - v)) := by
  rw [carry_fee _ _ _ hu ((shift_le x (neg_nonpos.mpr hu)).trans ha),
    carry_fee _ _ _ hv ((shift_le y (neg_nonpos.mpr hv)).trans hb)]
  refine (carried_gap _ _ _ _ _ hH _).trans_eq ?_
  rw [restrict_shift, restrict_shift]
  conv_lhs =>
    rhs
    rw [show -v = (u - v) + -u by ring, ← shift_shift]
  rw [gap_shift_shift]

end OAI.NumberTheory.Langlands.Portrait
