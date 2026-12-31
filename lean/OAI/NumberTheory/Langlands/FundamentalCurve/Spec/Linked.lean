module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Hue
import OAI.NumberTheory.Langlands.CocycleCalculus

/-!
# Transport of cost profiles and promotion

Linked meters satisfy exact displacement by the edge. This is visible
under pair-placement. Together with agreement on column tuples, this
identifies both latent-cost meters. Then the exact gauge upgrade applies
to all cost-profile cells; promotion yields visibility on dense strike sets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac Topology

attribute [local instance] rankCC heightInner

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} [R.Full] {P : R.B} {s : Scalar R}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V]
  {r : Label (P ⊗ₒ P) (Rotation V)} {u : Label P (Rotation V)}
  {F : Test P d V} {B : Test P d' V}
  {e : V →L[ℝ] s.H}

open Gauge
attribute [local instance] costMeasurable costBorel

variable {L M : Type} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]

section

def Lag (r : Meter L (Rotation V)) (m n : Meter L C(V, ℝ)) :=
  r.Joint n ∧ (r.prod n).Read m (fun x => rotationAction.onCost x.1 x.2)

variable {z : Meter L (Rotation V)} {m n : Meter L C(V, ℝ)}

omit [Division] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
theorem Lag.push (h : Lag z m n) (f : RankHom L M) :
    Lag (z.push f) (m.push f) (n.push f) := by
  rw [Lag, ← h.1.push_prod]
  exact ⟨h.1.push _, h.2.push _⟩

theorem Lag.of_push [RankCC L] {f : RankHom L M} (hf : 0 < f.scale)
    (h : Lag (z.push f) (m.push f) (n.push f)) : Lag z m n := by
  have j := Meter.Commute.joint ((Meter.commute_push_iff hf).mp h.1.commute)
  refine ⟨j, h.2.measurable, Meter.push_injective hf ?_⟩
  beta_reduce
  rw [Meter.push_map, j.push_prod]
  exact h.2.map_eq

end

-- Alias with wire inference
abbrev profile {F : Test P d V} (m : Chart F) : Label (F.full 0) C(V, ℝ) :=
  m.snd

def Linked (r : Label (P ⊗ₒ P) (Rotation V)) (m : Chart F) (n : Chart B) :=
  Lag (edge24 r (F.A 0) (B.A 0)) ((profile m).cyl _) ((profile n).lcyl _)

theorem Setting.palette_linked (K : Setting s r u) (h : F.Valid s r) (hb : B.Valid s r) :
    Linked r (palette e u F) (palette e u B) := by
  unfold Linked
  rw [K.edge24_eq]
  have j := Meter.joint_cyl_lcyl (F.color u) (B.color u)
  let p := (F.color u).pair (B.color u)
  have edge : p.Read ((u.lcyl _).cross (u.lcyl _)) (fun x => x.1.2 * x.2.2⁻¹) :=
    (j.left.trans ((K.read_right h).push _)).mul
      (j.right.trans ((K.read_right hb).push _)).inv
  have left : p.Read ((profile (palette e u F)).cyl _)
      (fun x => rotationAction.onCost x.1.2 (tariff e)) :=
    j.left.trans (read_palette.snd.push _)
  have right : p.Read ((profile (palette e u B)).lcyl _)
      (fun x => rotationAction.onCost x.2.2 (tariff e)) :=
    j.right.trans (read_palette.snd.push _)
  refine ⟨edge.joint right, rotationAction.costAction.continuous.measurable, ?_⟩
  exact ((edge.prod right).map _ _).eq left (.of_forall fun x => by
    dsimp only
    rw [← rotationAction.costAction.mul, inv_mul_cancel_right])

omit [Division] in
private theorem scale_pos (f : RankHom L M) (h : 0 < rk (⊤ : M)) :
    0 < f.scale := by
  apply f.scale_nonneg.lt_of_ne
  intro he
  rw [← show f ⊤ = ⊤ from f.map_top', f.rk_apply, ← he, zero_mul] at h
  exact lt_irrefl _ h

variable {A : Test P d V} {a : RankHom (BaseCuts F) L} {b : RankHom (BaseCuts A) L}
  {Q : IndepPair L L M} {z : Meter M (Rotation V)}
  {m : Chart F} {n : Chart A} {core warm : Set L}

section

omit [FiniteDimensional ℝ V] [BorelSpace V]

omit [R.Full] in
theorem PlacesPair.lag (h : PlacesPair r Q z F A a b) (hl : Linked r m n) :
    Lag z ((m.push a).snd.onLeft Q) ((n.push b).snd.onRight Q) := by
  obtain ⟨f,hf,hg,rfl⟩ := h
  rw [Meter.snd_push, Meter.snd_push]
  have left : (m.snd.push a).onLeft Q = ((profile m).cyl _).push f :=
    Meter.ext fun _ _ => (hf _).symm
  have right : (n.snd.push b).onRight Q = ((profile n).lcyl _).push f :=
    Meter.ext fun _ _ => (hg _).symm
  rw [left, right]
  exact Lag.push hl _

omit [R.Full] in
theorem Placement.spans (h : Placement r F A a b Q z) (hs : Spans F) : Spans A := by
  unfold Spans
  rw [← Meter.law_push _ (scale_pos b h.top), ← h.agree, Meter.law_push _ (scale_pos a h.top)]
  exact hs

omit [InnerProductSpace ℝ V] in
theorem Promotes.masks (h : Promotes F A a b core warm) : HasMasks F ∧ HasMasks A :=
  ⟨fun x hx q hq => ⟨(h x hx q hq).choose⟩,
    fun x hx q hq => ⟨(h x hx q hq).choose_spec.choose⟩⟩

end

omit [BorelSpace V] in
theorem Placement.visible [MetricSpace L] [RankMetric L]
    (h : Placement r F A a b Q z) (hp : Upgrade Q z core warm)
    (hw : Cells warm (F.m.push a)) (he : Promotes F A a b core warm)
    (hm : Hue F m) (hn : Hue A n) (hl : Linked r m m) (hr : Linked r n m) :
    Transparent F A a b warm ∧ ∀ x, x ≠ 0 → Dense {t | VisibleCall F x t} := by
  have lag := h.first.lag hl
  have eq : m.push a = n.push b := by
    apply Meter.ext_prod
    · rw [Meter.fst_push, Meter.fst_push, hm.first, hn.first, h.agree]
    · apply Meter.push_injective (f := Q.leftHom' h.top.le) h.top
      exact lag.2.eq (h.second.lag hr).2 (.of_forall fun _ => rfl)
  have common x q (i : Mask F.full (theta q x)) (j : Mask A.full (theta q x)) t :
      a (i.gt t) = b (j.gt t) := by
    rw [hm.gt, hn.gt]
    exact congrArg (fun n => Meter.cell n (line q x t)) eq
  have hy : Cells warm (m.push a).fst := by rwa [Meter.fst_push, hm.first]
  have k : Cells core (m.push a) := by
    apply hm.generated.push a core hp.corePart (fun E => hp.sub (hy E))
    intro x hx q hq
    obtain ⟨i,j,hd⟩ := he x hx q hq
    refine hd.mono fun t ht => ?_
    change a (m.cell (line q x t)) ∈ core
    rw [← hm.gt q x i t]
    exact (ht (common x q i j t)).1
  have kw : Cells warm (m.push a) := by
    apply hp.warmPart.cells_prod hy
    exact hp.cells rotationAction.costAction lag (k.read (Meter.read_snd _))
  have ht : Transparent F A a b warm := by
    refine ⟨common, fun x q i t => ?_⟩
    rw [hm.gt]
    exact kw _
  refine ⟨ht, fun x hx => ?_⟩
  obtain ⟨i,j,hd⟩ := he x hx (-2) (.inl rfl)
  exact hd.mono fun t ht' => (ht' (common x _ i j t)).2 rfl (ht.promoted x _ i t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
