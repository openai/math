module

public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.Meter.Categorical
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Meter inside a wire

Although a wire need not preserve exact sequences, binary idempotents
give exact splittings, so meters still push forward with precise laws.
-/

public section
noncomputable section

open Set
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.Meter

variable {C : Ac} [Abel C] [Measured C] [Tensor C]
  {X : C} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (m : Meter (Sb X) A)
  (S : WireSys C) (hS : S.mass = len C) {a b : Set A}

private def block (a) := S.map (m.proj a) ⊤

private theorem block_mono (ha : MeasurableSet a) (hb : MeasurableSet b) (h : a ⊆ b) :
    m.block S a ≤ m.block S b := by
  unfold block
  rw [← inter_eq_left.mpr h, m.proj_inter ha hb, S.map_seq]
  exact S.map_mono _ le_top

private theorem block_union (ha : MeasurableSet a) (hb : MeasurableSet b) :
    m.block S (a ∪ b) = m.block S a ⊔ m.block S b := by
  apply le_antisymm _ (sup_le
    (m.block_mono S ha (ha.union hb) subset_union_left)
    (m.block_mono S hb (ha.union hb) subset_union_right))
  rw [block, m.proj_union ha hb, sub_eq_add_neg]
  apply (S.map_add_le _ _ _).trans
  rw [S.map_neg]
  exact sup_le (S.map_add_le _ _ _)
    ((m.block_mono S (ha.inter hb) ha inter_subset_left).trans le_sup_left)

include hS in
private theorem rk_block_le (a) : rk (m.block S a) ≤ rk (m.cell a) := by
  rw [block, ← Sb.lift_incl (m.cell a) (m.proj a) (by simp), S.map_seq,
    S.rk_map_eq_sub]
  exact (sub_le_self _ (S.rk_nonneg _)).trans ((S.rk_le_mass _).trans_eq (by
    rw [hS]; rfl))

private lemma block_univ : m.block S univ = ⊤ := by simp [block]

include hS in
private theorem rk_block (ha : MeasurableSet a) : rk (m.block S a) = rk (m.cell a) := by
  have e := rk_sup_add_rk_inf (m.block S a) (m.block S aᶜ)
  rw [← block_union m S ha ha.compl, union_compl_self, block_univ, S.rk_top, hS] at e
  have e' := rk_sup_add_rk_inf (m.cell a) (m.cell aᶜ)
  rw [(m.cell_isCompl ha).sup_eq_top, (m.cell_isCompl ha).inf_eq_bot,
    Sb.rk_bot, Sb.rk_top] at e'
  linarith [m.rk_block_le S hS a, m.rk_block_le S hS aᶜ,
    S.rk_nonneg (m.block S a ⊓ m.block S aᶜ)]

def inWire : Meter (S.pred X) A where
  cell := m.block S
  cell_empty := by simp [block]
  cell_univ := m.block_univ S
  cell_union := m.block_union S
  cell_not_meas h := by simp [block, proj_not_meas m h]
  measure := m.measure
  measure_apply ha := by
    rw [m.measure_apply ha, m.rk_block S hS ha, Sb.rk_bot, S.rk_bot]
  cell_inter {a b} ha hb := by
    by_contra ne
    have h := rk_strictMono (lt_of_le_of_ne (le_inf
      (m.block_mono S (ha.inter hb) ha inter_subset_left)
      (m.block_mono S (ha.inter hb) hb inter_subset_right)) ne)
    have e := rk_sup_add_rk_inf (m.block S a) (m.block S b)
    rw [← block_union m S ha hb, m.rk_block S hS (ha.union hb),
      m.rk_block S hS ha, m.rk_block S hS hb, cell_union m ha hb] at e
    rw [m.rk_block S hS (ha.inter hb), cell_inter m ha hb] at h
    linarith [rk_sup_add_rk_inf (m.cell a) (m.cell b)]

@[simp] theorem measure_inWire : (m.inWire S hS).measure = m.measure := by rfl

theorem cell_inWire (a) : (m.inWire S hS).cell a = S.map (m.proj a) ⊤ := by rfl

theorem binary_inWire_iff (ha : MeasurableSet a) (u : S.pred X) :
    Binary ((m.inWire S hS).cell a) ((m.inWire S hS).cell aᶜ) u ↔
    S.map (m.proj a) u ≤ u := by
  have h1 : S.map (m.proj a) u ≤ (m.inWire S hS).cell a := by
    rw [cell_inWire]
    exact S.map_mono _ le_top
  have h2 : S.map (m.proj aᶜ) u ≤ (m.inWire S hS).cell aᶜ := by
    rw [cell_inWire]
    exact S.map_mono _ le_top
  constructor
  · intro h
    rw [Binary.iff_projection ((m.inWire S hS).cell_isCompl ha)] at h
    refine (le_inf ?_ h1).trans h
    have i := S.map_add_le (aid _) (-m.proj aᶜ) u
    rw [S.map_neg, S.map_aid, ← sub_eq_add_neg, ← m.proj_compl ha.compl, compl_compl] at i
    exact i.trans (sup_le_sup_left h2 _)
  · intro h
    have hc := S.map_add_le (aid _) (-m.proj a) u
    rw [S.map_neg, S.map_aid, ← sub_eq_add_neg, ← m.proj_compl ha, sup_eq_left.mpr h] at hc
    have i := S.map_add_le (m.proj a) (m.proj aᶜ) u
    rw [show m.proj a + m.proj aᶜ = aid _ by rw [m.proj_compl ha, add_sub_cancel], S.map_aid] at i
    exact Binary.of_le (i.trans (sup_le_sup (le_inf h h1) (le_inf hc h2)))

theorem inWire_map {f : A → B} (hf : Measurable f) :
    (m.map f hf).inWire S hS = (m.inWire S hS).map f hf := by
  refine Meter.ext fun s hs => ?_
  rw [cell_inWire, m.proj_map hf hs, cell_map _ hs, cell_inWire]


variable {Y : C}

theorem inWire_via (e : IsoA X Y) :
    (m.via e).inWire S hS = (m.inWire S hS).push (S.rankIso e) := by
  refine Meter.ext fun s _ => ?_
  rw [cell_inWire, via, proj_push_iso, S.map_seq, S.map_seq, S.map_inv_top,
    cell_push, cell_inWire, S.rankIso_apply]

variable [TensorMeasured C] (n : Meter (Sb Y) B)
variable [S.Independent]

theorem inWire_onLeft :
    (m.onLeft (Sb.pair X Y)).inWire S hS = (m.inWire S hS).onLeft (S.pair X Y) := by
  refine Meter.ext fun s _ => ?_
  rw [cell_inWire, proj_onLeft, cell_onLeft, cell_inWire, S.pair_left_apply,
    S.ten.cyl_map, S.ten.cyl_top]

theorem inWire_onRight :
    (n.onRight (Sb.pair X Y)).inWire S hS = (n.inWire S hS).onRight (S.pair X Y) := by
  refine Meter.ext fun s _ => ?_
  rw [cell_inWire, proj_onRight, cell_onRight, cell_inWire, S.pair_right_apply,
    S.ten.lcyl_map, S.ten.lcyl_top]

variable {m n}

/-- The joint meter on wire. -/
theorem BoxJoint.inWire (h : m.BoxJoint n) :
    ((m.spaceTensor n).inWire S hS).fst = (m.inWire S hS).onLeft (S.pair X Y) ∧
    ((m.spaceTensor n).inWire S hS).snd = (n.inWire S hS).onRight (S.pair X Y) := by
  rw [fst, snd, ← inWire_map, ← inWire_map, ← inWire_onLeft, ← inWire_onRight]
  constructor
  · exact congrArg (fun m => Meter.inWire m S hS) h.fst_prod
  · exact congrArg (fun m => Meter.inWire m S hS) h.snd_prod


theorem BoxJoint.inWire_spaceTensor (h : m.BoxJoint n) :
    (m.spaceTensor n).inWire S hS =
      (m.inWire S hS).tensor (n.inWire S hS) (S.pair X Y) := by
  obtain ⟨p,q⟩ := h.inWire S hS
  exact (Meter.prod_unique p q).symm

variable {m : Meter (Sb X) ℝ} {n : Meter (Sb Y) ℝ}

theorem BoxJoint.inWire_tensorAdd (h : m.BoxJoint n) :
    (m.tensorAdd n).inWire S hS =
      ((m.inWire S hS).tensor (n.inWire S hS) (S.pair X Y)).map
        (fun p => p.1 + p.2) (by fun_prop) := by
  rw [tensorAdd, inWire_map, h.inWire_spaceTensor S hS]

end OAI.NumberTheory.Langlands.Meter
