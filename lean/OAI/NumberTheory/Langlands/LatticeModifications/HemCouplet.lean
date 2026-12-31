module

public import OAI.NumberTheory.Langlands.LatticeModifications.Awl
public import OAI.NumberTheory.Langlands.LatticeModifications.HemKnot.Hitch
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Two signed charts through a tie
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Dust Supply Emission PIT
open scoped Ac

namespace Awl

variable {L : Type} [Field L] [NumberField L] {B : Backdrop} {S : FieldSetup L}
  {g : Foundry B S} {G H : WireSys B.N}

section
variable (g) (μ : G.Spec H) (m : (B.script S G).Record)

private lemma raw (A) :
    μ.op.sp (g.raw G m A) = g.raw H (Tender.sendRecord μ m) A := by
  erw [Foundry.raw, WireSys.Spec.sp_cyl, WireSys.Spec.op_sp]
  rfl

private lemma sp_inf {C : Ac} {G H : PP C} (f : SpMap G.toRawPP H.toRawPP)
    {ι : Type} [Fintype ι] {X : C}
    {u : ι → G.pred X} {v : ι → H.pred X} (p : ∀ i, f.sp (u i) ≤ v i) :
    f.sp (Finset.univ.inf u) ≤ Finset.univ.inf v :=
  Finset.le_inf fun i h => (f.mono (Finset.inf_le h)).trans (p i)

private lemma nulls {ι : Type} [Fintype ι] (J) (A : ι → Badges) :
    μ.op.sp (g.nulls G m J A) ≤ g.nulls H (Tender.sendRecord μ m) J A := by
  unfold Foundry.nulls
  refine sp_inf _ (fun i => (μ.op.sp_pre_le ..).trans ?_)
  erw [WireSys.Spec.sp_cyl, raw]
  exact le_rfl

private lemma ink (c) :
    μ.op.sp (g.ink G m c) ≤ g.ink H (Tender.sendRecord μ m) c :=
  (μ.op.sp_pre_le ..).trans (H.op.pre_mono _ (nulls ..))

end

/-- Factorization criterion through all the active eyes. -/
private lemma factors {K : Ac.{0}} [Tensor K] {m : Mill K Badge} (L : Armor)
    {G : TFun K L.B.N} {B} {u z : Chart m G}
    (hu : u.Valid B) {c : Cell Badge} (hc : c.Fits B)
    (e : ∀ v, ((L.eye v).eval.map (u.cob c)).ker ≤ ((L.eye v).eval.map (z.cob c)).ker) :
    ((u.signed c).up ≫ₐ (z.col c).down) ≫ₐ z.weave.retract c ≫ₐ z.weave.inc c =
    (u.signed c).up ≫ₐ (z.col c).down := by
  have h : (u.signed c).up ≫ₐ u.cob c = 0 := by
    rw [Chart.cob, ← Mor.seq_assoc]
    change u.weave.inc c ≫ₐ _ = 0
    erw [Mor.seq_sub, Mor.seq_aid, ← Mor.seq_assoc, hu.signed.split hc,
      Mor.aid_seq, sub_self]
    rfl
  have hz : (u.signed c).up ≫ₐ z.cob c = 0 := by
    apply L.joint
    intro v
    rw [AF.map_seq, AF.map_zero]
    refine Mor.range_le_ker_iff.mp ((Mor.range_le_ker_iff.mpr ?_).trans (e v))
    erw [← AF.map_seq, h, AF.map_zero]
  rw [Chart.cob, ← Mor.seq_assoc] at hz
  erw [Mor.seq_sub, Mor.seq_aid, sub_eq_zero] at hz
  exact hz.symm

variable {μ : G.Spec H} {k : Awl μ} {w : g.Shop}

theorem Tied.hem (t : k.Tied w) {m : (B.script S G).Record}
    (a : m.Sound) (b : (Tender.sendRecord μ m).Sound) :
    (w.chart k.x m).Hemmed (w.chart k.y (Tender.sendRecord μ m)) m.tray.badges := by
  let n := Tender.sendRecord μ m
  have fst : (w.chart k.x m).Valid _ := t.key₁.shiny.valid _ a
  have snd : (w.chart k.y n).Valid _ := t.key₂.shiny.valid _ b
  have same {A : Badges} (hc : A ⊆ m.tray.badges) (v : k.y.a.View) :
      ((k.y.a.eye v).eval.map ((w.chart k.x m).π A)).ker =
      ((k.y.a.eye v).eval.map ((w.chart k.y n).π A)).ker := by
    refine (t.key₁.ker v m A a hc).trans (Eq.trans ?_ (t.key₂.ker v n A b hc).symm)
    change (k.twist v).sp _ = _
    erw [t.tie, WireSys.Spec.comp_sp, raw]
    rfl
  refine ⟨fst, snd, t.key₁.shiny.flat _ a, t.key₂.shiny.flat _ b,
    fun hc => Chart.base_crit _ fst hc (fun v => (same hc v).le),
    fun hc => Chart.base_crit _ snd hc (fun v => (same hc v).ge), ?_⟩
  intro c hc
  refine factors k.y.a fst hc (fun v => ?_)
  refine (t.key₁.mark v m c a hc).le.trans (le_trans ?_ (t.key₂.mark v n c b hc).ge)
  change (k.twist v).sp _ ≤ _
  erw [t.tie, WireSys.Spec.comp_sp]
  exact (k.y.special v).mono (ink ..)

end Awl

open Probe

theorem AwlLaw.of [ChartKit] [Forge.DialLaw] [TintLaw] [DayLaw]
    [CanvasLaw] [CastLaw] [Test.RFLaw] : AwlLaw := by
  constructor
  intro _ L _ _ B S g G H μ k w I U v m s d F σ t src tgt
  let z : HemKnot g.costumer ((B.script S G).theme I) ((B.script S H).theme I) :=
    { lhs := (k.source w U v m).actor
      view := v
      y := fun _ => w.chart k.y
      m := m
      plan := fun i => (Tender.promote μ m i).plan }
  have h : z.Fitting U :=
    ⟨(src.sound.and tgt.sound).mono (fun _ hm => t.hem hm.1 hm.2),
      src.sound, tgt.sound, .of_forall fun _ => ⟨_, t.key₁.shiny, t.key₂.shiny⟩⟩
  exact h.hooked src tgt σ

end OAI.NumberTheory.Langlands.LatticeModifications
