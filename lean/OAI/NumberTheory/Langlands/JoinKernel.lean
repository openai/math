module

public import OAI.NumberTheory.Langlands.PortraitResid

/-!
# Residue kernel to a join lattice
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

private lemma quadrant {X : Type*} [Lattice X] [Ranked X]
    {x y x' y' : X} (hx : x' ≤ x) (hy : y' ≤ y) :
    gap (x ⊓ y) x' - gap (x ⊓ y) (x' ⊔ y') = gap x x' - gap x (x' ⊔ y') := by
  let a := x ⊓ y
  let z := x' ⊔ y'
  change gap a x' - gap a z = gap x x' - gap x z
  have h : x' ≤ z := le_sup_left
  have g : a ≤ x := inf_le_left
  have k : x ⊓ z = (a ⊓ z) ⊔ x' := by
    refine le_antisymm ?_ (sup_le (inf_le_inf_right z g) (le_inf hx h))
    rw [inf_comm, sup_inf_assoc_of_le y' hx]
    exact sup_le le_sup_right (le_sup_of_le_left (le_inf (le_inf inf_le_right
      (inf_le_left.trans hy)) (le_trans inf_le_left le_sup_right)))
  have m : (a ⊓ z) ⊓ x' = a ⊓ x' := by rw [inf_assoc, inf_eq_right.mpr h]
  have q := gap_eq (a ⊓ z) x'
  rw [gap, m, ← k] at q
  unfold gap
  rw [inf_eq_right.mpr hx]
  linarith


open scoped Ac

private lemma through_kernel {C : Ac} [Abel C] [Measured C]
    {A B : C} (f : Mor A B) (S : Sb A)
    (h : rk S - rk (f.push S) = rk (⊤ : Sb A) - rk f.range) :
    f.ker ≤ S := by
  rw [← inf_eq_right]
  apply eq_of_le_of_rk_ge inf_le_right
  have a := (len C).sb_push_add f S
  have b := (len C).sb_push_add f ⊤
  rw [Mor.push_top, top_inf_eq] at b
  simp only [← Sb.rk_eq] at a b
  linarith

namespace Portrait

open CategoryTheory.Langlands Geometry.Langlands

open Filter Topology
universe u
variable [ResidueKit.{u}] [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {P : FG C} {L : LForm P} {A B E : FB C} {x y z : L.Cell}
  (a : Portrait x A) (b : Portrait y B)

private lemma ratioInc (h : y ≤ x) :
    Tendsto (fun d => gap y (BT.shift x (-d)) / d) (𝓝[>] 0)
      (𝓝 (rk ((res C).map (b.inc a h)).range)) := by
  refine (rk_res (b.inc a h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [rk_inc _ _ _ (show 0 < d from hd).le]

include b in
theorem ker_inc_le_log (e : Portrait z E) (h : z = x ⊔ y) (hx : x ≤ z) :
    ((res C).map (a.inc e hx)).ker ≤ (a.resid.log y).ge 0 := by
  subst z
  obtain ⟨D,⟨d⟩⟩ : ∃ D, Nonempty (Portrait (x ⊓ y) D) := by
    refine exists_iff.mpr ⟨a.form ⊓ b.form, ?_⟩
    rw [← Finish.inf_mk, a.mk_form, b.mk_form]
    rfl
  rw [Resid.ge_log]
  simp only [neg_zero, shift_zero]
  erw [resid_image a d]
  apply through_kernel
  erw [← Mor.range_seq, ← AF.map_seq, inc_trans]
  have t := (a.ratioInc a le_rfl).sub (e.ratioInc a hx)
  rw [inc_refl, AF.map_aid, Mor.range_aid] at t
  refine tendsto_nhds_unique ?_ t
  refine ((a.ratioInc d inf_le_left).sub (e.ratioInc d
    (inf_le_left.trans hx))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : -t ≤ 0 := neg_nonpos.mpr (show 0 < t from ht).le
  rw [shift_sup, ← sub_div, ← sub_div, quadrant (shift_le _ this) (shift_le _ this)]

end Portrait
end OAI.NumberTheory.Langlands
