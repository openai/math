module

public import OAI.NumberTheory.Langlands.WireSys.Rigid
public import OAI.NumberTheory.Langlands.Meter.IsTag.Tag
public import OAI.NumberTheory.Langlands.Meter.MulJoint
import OAI.NumberTheory.Langlands.CocycleDeck
import OAI.NumberTheory.Langlands.CocycleMap
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.Meter.TagSection
import OAI.NumberTheory.Langlands.Meter.Separate
import OAI.NumberTheory.Langlands.Polarize
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Tickets

Fix a cocycle p and a splitting label u in an extension. We are interested
in families of cuts x(g) "varying with u": all left-translates x(ag),
when tagged under u, are back in the base. We call this record of tagged
cuts their ticket.

The generator family consisting of cells of right shifts of u has a ticket,
computed from p. So do families generated from these and constants from
the base, and ticket computation is functorial in this generation.
For a rigid cocycle, every continuous family with a ticket has constant rank
(by polarization), computed from the ticket. This computation is the key to
the proof that adjoining u has the expected universal property.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
open Meter _root_.MeasureTheory

variable {C : Ac} [Tensor C] {S T : WireSys C} [T.Independent]
  {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {X Y Z : C}

/-- Family of cuts with a ticket in the base. -/
structure Ticket (f : S.Emb T) (u : T.Label X G)
    (x : G → T.pred Y) (B : G → S.pred (X ⊗ₒ Y)) : Prop where
  cont : Continuous x
  spec (a : G) : u.IsTag (T.pair X Y) (fun g ↦ x (a * g)) (f (B a))

namespace Ticket

open MeasureTheory.Langlands

variable {f : S.Emb T} {u : T.Label X G}
  {x y : G → T.pred Y} {A B : G → S.pred (X ⊗ₒ Y)}


lemma const (f : S.Emb T) (u : T.Label X G) (b : S.pred Y) :
    Ticket f u (fun _ ↦ f b) (fun _ ↦ S.ten.lcyl X b) :=
  ⟨continuous_const, fun _ ↦ by rw [f.app_lcyl]; exact u.isTag_const ..⟩

lemma sup (hx : Ticket f u x A) (hy : Ticket f u y B) :
    Ticket f u (fun g ↦ x g ⊔ y g) (fun a ↦ A a ⊔ B a) :=
  letI := RankMetric.topologicalLattice (T.pred Y)
  ⟨hx.cont.sup hy.cont, fun a ↦ by rw [f.app_sup]; exact (hx.spec a).sup (hy.spec a)⟩

lemma inf (hx : Ticket f u x A) (hy : Ticket f u y B) :
    Ticket f u (fun g ↦ x g ⊓ y g) (fun a ↦ A a ⊓ B a) :=
  letI := RankMetric.topologicalLattice (T.pred Y)
  ⟨hx.cont.inf hy.cont, fun a ↦ by rw [f.app_inf]; exact (hx.spec a).inf (hy.spec a)⟩

lemma map (hx : Ticket f u x A) (i : Mor Y Z) :
    Ticket f u (fun g ↦ T.map i (x g)) (fun a ↦ S.map (X ◁ₐ i) (A a)) :=
  ⟨(T.continuous_map i).comp hx.cont,
    fun a ↦ by rw [f.app_map]; exact (hx.spec a).wire_map _⟩

lemma pre (hx : Ticket f u x A) (i : Mor Z Y) :
    Ticket f u (fun g ↦ T.pre i (x g)) (fun a ↦ S.pre (X ◁ₐ i) (A a)) :=
  ⟨(T.continuous_pre i).comp hx.cont,
    fun a ↦ by rw [f.app_pre]; exact (hx.spec a).wire_pre _⟩


lemma cyl (hx : Ticket f u x A) (Z : C) :
    Ticket f u (fun g ↦ T.ten.cyl Z (x g)) (fun a ↦ S.ten.cyl12 Z (A a)) := by
  refine ⟨(T.continuous_cyl Z).comp hx.cont, fun a ↦ ?_⟩
  rw [TensorPP.cyl12, f.app_map, f.app_cyl]
  exact (hx.spec a).wire_cyl _

lemma lcyl (hx : Ticket f u x A) (Z : C) :
    Ticket f u (fun g ↦ T.ten.lcyl Z (x g)) (fun a ↦ S.ten.cyl13 Z (A a)) :=
  (hx.cyl Z).map (tBraid ..).hom

variable [IsTopologicalGroup G]

lemma left (hx : Ticket f u x A) (b : G) :
    Ticket f u (fun g ↦ x (b * g)) (fun a ↦ A (b * a)) :=
  ⟨hx.cont.comp (continuous_const.mul continuous_id),
    fun a ↦ by simpa only [mul_assoc] using hx.spec (b * a)⟩

lemma shift [MeasurableMul₂ G] (hx : Ticket f u x A) (b : G) :
    Ticket f (u.shift b⁻¹) (fun g ↦ x (g * b)) A := by
  refine ⟨hx.cont.comp (continuous_id.mul continuous_const), fun a ↦ ?_⟩
  have h : (u.shift b⁻¹).Read u (· * b) := by
    have h' : (u.shift b⁻¹).Read ((u.shift b⁻¹).shift b) (· * b) := read_map ..
    simpa using h'
  simpa only [mul_assoc] using h.isTag (hx.spec a)


variable [PolishSpace G] [CompactSpace G] [BorelSpace G]

lemma event [T.Complete] {p : S.Label (X ⊗ₒ X) G} (hu : T.Splits X (f.label p) u)
    (hl : u.law = haarProb G) {D : Set G} (hD : MeasurableSet D) :
    Ticket f u (fun g ↦ (u.shift g⁻¹).cell D)
      (fun a ↦ p.cell ((fun z ↦ z⁻¹ * a⁻¹) ⁻¹' D)) := by
  refine ⟨(continuous_shift_cell hl D).comp continuous_inv, fun a ↦ ?_⟩
  have hm : MeasurableSet ((fun z ↦ z⁻¹ * a⁻¹) ⁻¹' D) := (measurable_inv.mul (measurable_const (a := a⁻¹))) hD
  rw [← f.cell_label, show f.label p = u.cross u from hu, (u.read_cross u).cell_eq hm]
  refine (u.isTag_tensor (T.pair X X) u (u.joint_cyl_lcyl u)
    ((show Measurable (fun z : G × G ↦ z.1 * z.2⁻¹) by fun_prop) hm)).congr (.of_forall fun g ↦ ?_)
  dsimp only [Meter.shift]
  rw [cell_map _ hD]
  congr 1
  ext h
  simp only [Set.mem_preimage, mul_inv_rev, inv_inv, mul_assoc]

omit [IsTopologicalGroup G] [PolishSpace G] [CompactSpace G] [BorelSpace G] in
lemma tag (hx : Ticket f u x A) :
    u.IsTag (T.pair X Y) x (f (A 1)) := by
  simpa only [one_mul] using hx.spec 1

variable [S.Attained]

omit [IsTopologicalGroup G] [PolishSpace G] [CompactSpace G] in
lemma upper (hx : Ticket f u x A) (hY : 0 < T.mass Y) (t : ℝ) :
    f.range.mem (u.cell {g | t < rk (x g) / T.mass Y}) := by
  let D := {g | t < rk (x g) / T.mass Y}
  change f.range.mem (u.cell D)
  rcases lt_or_ge t 0 with ht | ht
  · rw [show D = Set.univ from Set.eq_univ_of_forall ?_, cell_univ]
    · exact f.range.top
    · exact fun g ↦ ht.trans_le (div_nonneg
        ((show rk (⊥ : T.pred Y) = 0 from T.len.bot) ▸ rk_mono bot_le) hY.le)
  rcases le_or_gt 1 t with ht' | ht'
  · rw [show D = ∅ from Set.eq_empty_of_forall_notMem ?_, cell_empty]
    · exact f.range.bot
    · exact fun g ↦ not_lt_of_ge (((div_le_one hY).mpr (T.rk_le_mass _)).trans ht')
  apply f.attainClosed_range
  intro ε hε
  have hm : Measurable fun g ↦ rk (x g) := (continuous_rk.comp hx.cont).measurable
  obtain ⟨Z, y, hZ, ⟨B, hy⟩, hd⟩ := family_polarize T (fun y ↦ ∃ B, Ticket f u y B)
    (fun ⟨_, h⟩ ↦ ⟨_, (h.cyl _).inf (h.lcyl _)⟩)
    (fun ⟨_, h⟩ ↦ ⟨_, (h.cyl _).sup (h.lcyl _)⟩)
    u.measure hY ⟨_, hx⟩ hm ⟨ht, ht'⟩ hε

  refine ⟨Z, f (B 1), hZ, f.app_mem_range _, ?_⟩
  have hD : MeasurableSet D := measurableSet_lt measurable_const (hm.div_const _)
  have ht : u.IsTag (T.pair X Z)
      (fun g ↦ if t < rk (x g) / T.mass Y then ⊤ else ⊥)
      (T.ten.cyl Z (u.cell D)) := by
    classical
    refine (u.isTag_plate (T.pair X Z) hD).congr (.of_forall fun g ↦ ?_)
    by_cases h : t < rk (x g) / T.mass Y <;> simp [D, h]
  rw [dist_eq_rdist, ht.rdist_eq hy.tag]
  simpa only [dist_eq_rdist] using hd

variable [T.Attained] {p : S.Label (X ⊗ₒ X) G}

lemma rk_const (hx : Ticket f u x A) (hr : S.Rigid X p) (hu : T.Splits X (f.label p) u)
    (a b : G) : rk (x a) = rk (x b) := by
  rcases (T.mass_nonneg Y).eq_or_lt with hY | hY
  · have h (g : G) : rk (x g) = 0 :=
      le_antisymm ((T.rk_le_mass _).trans hY.ge)
        ((show rk (⊥ : T.pred Y) = 0 from T.len.bot).symm.le.trans (rk_mono bot_le))
    rw [h, h]
  have hc : Continuous fun g ↦ rk (x g) / T.mass Y :=
    (continuous_rk.comp hx.cont).div_const _
  exact (div_left_inj' hY.ne').mp
    (hr f hu _ hc (u.cell_of_upper_translates _
      (isometry_iff_dist_eq.mpr f.dist_app).isClosedEmbedding.isClosed_range
      f.range.bot f.range.top f.range.sup f.range.inf hc
      (fun b t ↦ (hx.left b).upper hY t)) a b)

lemma rk_ticket (hx : Ticket f u x A) (hr : S.Rigid X p) (hu : T.Splits X (f.label p) u) :
    rk (A 1) = S.mass X * rk (x 1) := by
  rw [← f.rk_app, hx.tag.rk_eq T.len.bot,
    show (fun g ↦ rk (x g)) = fun _ ↦ rk (x 1) from funext fun g ↦ hx.rk_const hr hu _ _,
    integral_const, smul_eq_mul, measureReal_apply _ .univ, cell_univ, rk_top, f.mass_eq]
  rw [show rk (⊥ : T.pred X) = 0 from T.len.bot, sub_zero]

end Ticket

end OAI.NumberTheory.Langlands.WireSys
