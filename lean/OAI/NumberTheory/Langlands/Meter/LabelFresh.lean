module

public import OAI.NumberTheory.Langlands.LabelTensor
public import OAI.NumberTheory.Langlands.Meter.MulJoint
public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Fresh labels

Even in a non-independent wire system (notably after introducing a
spectator), a label can exhibit some independence. We say it is fresh
if, against every commuting label in a separate position, the joint law
is the product. This condition composes under pairing. Multiplying a
label by fresh Haar noise in a new position, universal for commutation,
also yields a fresh label.

We restrict to positive-mass wires and standard Borel targets of small
universe here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac
open _root_.MeasureTheory

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {m : S.Label X A} {n : S.Label Y B} {p : S.Label Z D}

/-- Labels commute in separate positions. -/
def Sep (m : S.Label X A) (n : S.Label Y B) : Prop :=
  (m.cyl Y).Commute (n.lcyl X)

/-- Always commutes, in separate positions. -/
def OpenSep (m : S.Label X A) : Prop :=
  ∀ {Y : C} {B : Type} [MeasurableSpace B] (n : S.Label Y B), m.Sep n

/-- Product law against commuting labels in separate positions. -/
def Fresh (m : S.Label X A) : Prop :=
  ∀ {Y : C} {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {n : S.Label Y B}, 0 < S.mass Y → m.Sep n →
    (m.pair n).law = m.law.prod n.law

theorem Sep.symm (h : m.Sep n) : n.Sep m := by
  rw [Sep, ← iso_braid_lcyl, ← m.iso_braid_cyl]
  exact (Commute.symm h).push _

theorem sep_assoc (q : S.Label (X ⊗ₒ Y) A) :
    q.Sep p ↔ (q.cyl12 Z).Commute ((p.lcyl Y).lcyl X) := by
  rw [cyl12_eq, ← iso_assoc_lcyl]
  exact (commute_push_iff (by simp)).symm

theorem Sep.sep13 (h : m.Sep p) (Y : C) :
    (m.cyl (Y ⊗ₒ Z)).Commute ((p.lcyl Y).lcyl X) := by
  rw [← cyl13_cyl, ← cyl13_lcyl]
  exact Commute.push _ h

theorem Sep.sep12 (h : m.Sep n) (Z : C) :
    (m.cyl (Y ⊗ₒ Z)).Commute ((n.cyl Z).lcyl X) := by
  rw [← cyl12_cyl, ← cyl12_lcyl]
  exact Commute.push _ h

variable [S.Complete] [StandardBorelSpace A] [StandardBorelSpace B]

theorem Sep.joint (h : m.Sep n) : (m.cyl Y).Joint (n.lcyl X) :=
  Commute.joint h

theorem Sep.pair_left (hm : m.Sep p) (hn : n.Sep p) (h : m.Sep n) :
    (m.pair n).Sep p := by
  rw [sep_assoc, pair, cyl12, h.joint.push_prod]
  apply Commute.prod_left _ _ (h.joint.push _)
  · rw [← cyl12, cyl12_cyl]; exact hm.sep13 Y
  · rw [← cyl12, cyl12_lcyl]; exact Commute.push _ hn

theorem Sep.pair_iff (h : m.Sep n) (hx : 0 < S.mass X) (hy : 0 < S.mass Y) :
    (m.pair n).Sep p ↔ m.Sep p ∧ n.Sep p := by
  refine ⟨?_, fun ⟨hm, hn⟩ ↦ hm.pair_left hn h⟩
  rw [sep_assoc]
  intro hp
  have hm := hp.map_left _ measurable_fst
  have hn := hp.map_left _ measurable_snd
  rw [← fst, cyl12, fst_push, pair, h.joint.fst_prod, ← cyl12, cyl12_cyl,
    ← cyl13_cyl, ← cyl13_lcyl] at hm
  rw [← snd, cyl12, snd_push, pair, h.joint.snd_prod, ← cyl12, cyl12_lcyl] at hn
  exact ⟨(commute_push_iff (f := S.rankCyl13 Y) (by simpa)).mp hm,
    (commute_push_iff (f := S.rankLCyl X) hx).mp hn⟩

variable [StandardBorelSpace D]

theorem law_assoc (hm : m.Sep n) (hp : m.Sep p) (hn : n.Sep p) :
    ((m.pair n).pair p).law =
      (m.pair (n.pair p)).law.map (fun z ↦ ((z.1, z.2.1), z.2.2)) := by
  let t := m.pair (n.pair p)
  have hj := (hm.symm.pair_left hp.symm hn).symm.joint
  have rm := hj.left
  have rn := hj.right.trans (hn.joint.left.push (S.rankLCyl X))
  have rp := hj.right.trans (hn.joint.right.push (S.rankLCyl X))
  have r : t.Read ((m.pair n).cyl12 Z) (fun z ↦ (z.1, z.2.1)) := by
    rw [cyl12, pair, hm.joint.push_prod, ← cyl12, cyl12_cyl, ← cyl12, cyl12_lcyl]
    exact rm.prod rn
  have rt : t.Read (((m.pair n).pair p).iso (tAssoc ..)) (fun z ↦ ((z.1, z.2.1), z.2.2)) := by
    rw [iso, pair, (hp.pair_left hn hm).joint.push_prod, ← iso, ← cyl12_eq,
      ← iso, iso_assoc_lcyl]
    exact r.prod rp
  exact (iso_law _ _).symm.trans rt.law_eq

theorem Fresh.pair (fm : m.Fresh) (fn : n.Fresh) (h : m.Sep n)
    (hx : 0 < S.mass X) (hy : 0 < S.mass Y) :
    (m.pair n).Fresh := by
  intro Z D _ _ p hz hp
  obtain ⟨hm, hn⟩ := (h.pair_iff hx hy).mp hp
  rw [law_assoc h hm hn, fm (by rw [S.mass_tensor]; exact mul_pos hy hz)
    (h.symm.pair_left hm.symm hn).symm, fn hz hn, fm hy h, ← Measure.prodAssoc_prod]
  exact MeasurableEquiv.prodAssoc.map_symm_map

omit [S.Complete] [StandardBorelSpace A] in
theorem fresh_label_rank {s} (hs : MeasurableSet s) :
    rk (m.cell s) = S.mass X * m.law.real s := by
  simpa only [S.rk_bot, S.rk_top, sub_zero] using
    (m.measureReal_apply hs).symm.trans (m.measureReal_eq_mul_law s)

theorem Fresh.rk_rect (fm : m.Fresh) (h : m.Sep n) (hy : 0 < S.mass Y)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rk (S.ten.rect (m.cell s) (n.cell t)) = rk (m.cell s) * rk (n.cell t) := by
  rw [← cell_pair_of_joint h.joint hs ht, fresh_label_rank (hs.prod ht), fresh_label_rank hs,
    fresh_label_rank ht, fm hy h, S.mass_tensor]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_mul_mul_comm ..

theorem Sep.pair_self (h : m.Sep n) (hm : m.Sep m) (hn : n.Sep n) :
    (m.pair n).Sep (m.pair n) :=
  (hm.pair_left h.symm h).symm.pair_left (h.pair_left hn h).symm h

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.Meter

open MeasureTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Set

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace D]
  {m : S.Label X G} {n : S.Label Y G} {p : S.Label Z D}

private theorem mask_map (ν : Measure (G × D)) [IsFiniteMeasure ν] :
    ((haarProb G).prod ν).map (fun z ↦ (z.1 * z.2.1, z.2.2)) =
      (haarProb G).prod (ν.map Prod.snd) := by
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  have hf : Measurable (fun z : G × (G × D) ↦ (z.1 * z.2.1, z.2.2)) := by fun_prop
  rw [Measure.map_apply hf (hA.prod hB), Measure.map_apply measurable_snd hB,
    ← Measure.prod_prod, Measure.prod_apply_symm (hf (hA.prod hB)),
    Measure.prod_apply_symm (hA.prod (measurable_snd hB))]
  congr 1
  funext y
  exact measure_preimage_mul_right (haarProb G) y.1 {x | x ∈ A ∧ y.2 ∈ B}

variable [StandardBorelSpace G] [S.Complete]

omit [CompactSpace G] in
private theorem sep_of_mask (h : m.Sep n) (hm : m.Sep p)
    (hk : (m.cyl Y * n.lcyl X).Sep p) (hx : 0 < S.mass X) : n.Sep p := by
  rw [sep_assoc, cyl12, h.joint.push_mul] at hk
  have hs := h.joint.push (S.rankCyl12 Z)
  have hm' := hm.sep13 Y
  rw [← cyl12_cyl] at hm'
  have hn := hm'.inv_left.hasMul_left hk hs.mul.inv_left
  rw [← cyl12, cyl12_lcyl] at hn
  exact (commute_push_iff (f := S.rankLCyl X) hx).mp hn

private theorem law_mask (h : m.Sep n) (fm : m.Fresh) (ml : m.law = haarProb G)
    (hy : 0 < S.mass Y) :
    (m.cyl Y * n.lcyl X).law = haarProb G := by
  have r : (m.pair n).Read (m.cyl Y * n.lcyl X) (fun z ↦ z.1 * z.2) :=
    h.joint.left.mul h.joint.right
  rw [r.law_eq, fm hy h, ml]
  have := n.law_prob hy
  ext A hA
  rw [Measure.map_apply measurable_mul hA, Measure.prod_apply_symm (measurable_mul hA)]
  calc
    _ = ∫⁻ _ : G, haarProb G A ∂n.law := by
      congr 1
      funext y
      exact measure_preimage_mul_right _ y _
    _ = _ := by simp

theorem Fresh.mask (fm : m.Fresh) (hm : m.OpenSep) (ml : m.law = haarProb G)
    (hx : 0 < S.mass X) (n : S.Label Y G) (hy : 0 < S.mass Y) :
    (m.cyl Y * n.lcyl X).Fresh := by
  intro Z D _ _ p hz hk
  have h := hm n
  have hp := hm p
  have hn := sep_of_mask h hp hk hx
  have hj := (hp.pair_left hn h).joint
  have rw : (m.pair n).Read (m.cyl Y * n.lcyl X) (fun z ↦ z.1 * z.2) :=
    h.joint.left.mul h.joint.right
  have rp : ((m.pair n).pair p).Read ((m.cyl Y * n.lcyl X).pair p)
      (fun z ↦ (z.1.1 * z.1.2, z.2)) :=
    (hj.left.trans (rw.push _)).prod hj.right
  have qt : ((n.pair p).law.map Prod.snd) = p.law :=
    hn.joint.right.law_eq.symm.trans (p.lcyl_law hy)
  have hyz : 0 < S.mass (Y ⊗ₒ Z) := by rw [S.mass_tensor]; exact mul_pos hy hz
  rw [law_mask h fm ml hy, rp.law_eq, law_assoc h hp hn, fm hyz (hm _), ml,
    Measure.map_map rp.measurable (by fun_prop), ← qt]
  exact mask_map _

end OAI.NumberTheory.Langlands.Meter
