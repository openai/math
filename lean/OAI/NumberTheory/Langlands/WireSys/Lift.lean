module

public import OAI.NumberTheory.Langlands.WireSys.Resolution
public import OAI.NumberTheory.Langlands.WireSys.Root
import OAI.NumberTheory.Langlands.WireSys.Clopen
import OAI.NumberTheory.Langlands.CocycleDeck
import OAI.NumberTheory.Langlands.Meter.Stability
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActLift
import OAI.GroupTheory.Langlands.LiftCentral
import OAI.NumberTheory.Langlands.LieCompact
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Lifting the flow to a root

If some attained extension splits all translates of an effective Lie
cocycle, then the root for the cocycle at time zero also splits all of them:
splitting is clopen. So translations extend to the root by universality.
Stability of splitting gives properness for this group of lifts. The kernel
is accounted for by the compact Lie deck group. Thus the line lifts centrally.
-/

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac
open Filter Topology

universe v

attribute [local instance 90] polishSpace_of_lc

variable {C : Ac.{v}} [Tensor C] {S T : WireSys C}
  {a : S.RightAct (Multiplicative ℝ)} {X : C}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
  {p : S.Label (X ⊗ₒ X) G}

namespace LiftFlow

open GroupTheory.Langlands

variable {f : S.Emb T} {u : T.Label X G}
  {d : T.RightAct G}


theorem action (hd : IsDeck f u d)
    (hproper : IsProperMap (a.projLift f)) (hs : Function.Surjective (a.projLift f)) :
    ∃ b : T.RightAct (TimeGroup G), b.IsContinuous ∧
      (∀ z, (b.act z).comp f = f.comp (a.act z.1)) ∧
      (∀ g, b.act (1,g) = d.act g) := by
  let k : G →ₜ* a.Lift f := {
    toFun := fun g ↦ ⟨1, d.act g, fun _ x ↦ ⟨_, d.act_act_inv g x⟩, by simp [hd.comp]⟩
    map_one' := RightAct.Lift.ext rfl d.act_one
    map_mul' := fun g h ↦ RightAct.Lift.ext (one_mul _).symm (d.act_mul g h)
    continuous_toFun := RightAct.Lift.isEmbedding.continuous_iff.mpr
      (continuous_const.prodMk hd.cont.continuous_act)
  }
  have hker : IsCompactLie (a.projLift f).ker := by
    let j : G →ₜ* (a.projLift f).ker := {
      toFun := fun g ↦ ⟨k g, rfl⟩
      map_one' := Subtype.ext k.map_one
      map_mul' := fun g h ↦ Subtype.ext (k.map_mul g h)
      continuous_toFun := k.continuous.subtype_mk _ }
    apply IsCompactLie.of_surjective j
    rintro ⟨l, hl : l.g = 1⟩
    obtain ⟨g,hg⟩ := hd.onto l.iso (by simp [l.comm, hl])
    exact ⟨g, Subtype.ext (RightAct.Lift.ext hl.symm hg)⟩
  obtain ⟨s, hr, hc⟩ := liftCentral (a.projLift f) hproper hs

  let r : TimeGroup G →* a.Lift f := {
    toFun := fun z ↦ s z.1 * k z.2
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_assoc, mul_assoc,
        ← mul_assoc (s y.1), ← hc (k x.2), mul_assoc (k x.2)] }
  have cr : Continuous r :=
    (s.continuous.comp continuous_fst).mul (k.continuous.comp continuous_snd)
  refine ⟨(a.actLift f).comp r, fun _ x ↦ (a.isContinuous_actLift f x).comp cr, ?_, ?_⟩
  · intro z
    have hz : (r z).g = z.1 := by
      change (s z.1).g * 1 = _
      rw [mul_one]
      exact hr _
    change (r z).iso.comp f = _
    rw [(r z).comm, hz]
  · intro g
    change (s 1 * k g).iso = _
    rw [map_one, one_mul]
    rfl

variable [T.Independent] [T.Attained]

theorem onto (hp : S.Effective X p) (hf : IsRoot f X p)
    (hs : ∀ t, T.CanSplit X ((f.comp (a.act t)).label p)) :
    Function.Surjective (a.projLift f) := by
  intro t
  obtain ⟨u, hu⟩ := hf.canSplit
  obtain ⟨v, hv⟩ := hs t
  obtain ⟨e, he, -⟩ := hp.extension f hu (hf.gen hu) _ hv
  have onto := hf.minimal _ e (by
    rw [← Emb.comp_assoc, he, Emb.comp_assoc, ← a.act_mul, inv_mul_cancel,
      a.act_one, Emb.comp_id]) (hs t⁻¹)
  exact ⟨⟨t,e,onto,he⟩, rfl⟩


theorem proper (ha : a.IsContinuous) (hf : IsRoot f X p)
    (hX : 0 < T.mass X) (ho : Function.Surjective (a.projLift f)) :
    IsProperMap (a.projLift f) := by
  apply ha.proper_projLift
  intro U t ht
  obtain ⟨l,rfl⟩ := ho t
  have hbase {Y} (x : S.pred Y) :
      Tendsto (fun k : a.Lift f ↦ k.iso (f x)) U (𝓝 (l.iso (f x))) := by
    simp only [RightAct.Lift.iso_app]
    exact (f.isometry.continuous.tendsto _).comp (((ha x).tendsto _).comp ht)
  obtain ⟨u, hu⟩ := hf.canSplit
  let m (k : a.Lift f) := k.iso.label u
  have he k : (m k).edge = k.iso.label (f.label p) :=
    (show k.iso.label (f.label p) = (m k).edge from hu.emb k.iso).symm
  obtain ⟨g, h⟩ := Meter.tendsto_shift (U := U) m (m l) hX
    (.of_forall fun k ↦ k.iso.law_label u) (fun s ↦ by simp only [he]; exact hbase _)
  apply top_unique
  rw [← hf.gen hu]
  exact Sub.attain_le (sup_le
    (Emb.range_le_iff.mpr (fun x ↦ (Emb.mem_convergenceLocus ..).mpr ⟨_, hbase x⟩))
    (spanLabel_le.mpr (fun s ↦ (Emb.mem_convergenceLocus ..).mpr ⟨_, h s⟩)))
    (Emb.attainClosed_convergenceLocus ..)

end LiftFlow

open LiftFlow

/-- Resolve over a root. The common splitting extension is required for
the clopen argument. -/
public theorem Effective.resolve [S.Independent] [S.Attained] [T.Independent] [T.Attained]
    (eff : EffectiveTheorem.{v}) (hp : S.Effective X p) (ha : a.IsContinuous)
    (i : S.Emb T) (hs : ∀ t, T.CanSplit X ((i.comp (a.act t)).label p)) :
    ∃ (E : WireSys C) (_ : E.Independent) (_ : E.Attained) (f : S.Emb E)
      (R : Resolution a f X G),
      IsRoot f X p ∧ E.Splits X (f.label p) R.u := by
  have h0 : T.CanSplit X (i.label p) := by simpa using hs 1
  obtain ⟨E, _, _, f, e, rfl, hf⟩ := h0.exists_root hp.pos
  obtain ⟨u, hu⟩ := hf.canSplit
  obtain ⟨d, hd⟩ := hp.exists_deck hu (hf.gen hu)
  have hb := hp.toBalanced.emb f
  have ho : Function.Surjective (a.projLift f) := by
    apply onto hp hf
    have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
    refine connected_canSplit eff e _ (fun t ↦ hp.toBalanced.emb _) (fun s ↦ ?_)
      (fun t ↦ ?_) (i₀ := 1) ?_
    · exact f.isometry.continuous.comp (ha _)
    · rw [← Emb.comp_label, ← Emb.comp_assoc]
      exact hs t
    · simpa using hf.canSplit
  obtain ⟨b,hb',hover,hdeck⟩ := action hd (proper ha hf hb.pos ho) ho

  let R : Resolution a f X G := {
    d := b
    cont := hb'
    over := hover
    invariants x hx := by
      rw [← hd.fix]
      exact fun g _ ↦ by rw [← hdeck]; exact hx g
    u := u
    pos := hb.pos
    law := hb.law_splits hu
    regular := fun g ↦ by rw [hdeck, hd.label]
  }
  exact ⟨E, inferInstance, inferInstance, f, R, hf, hu⟩

end OAI.NumberTheory.Langlands.WireSys
