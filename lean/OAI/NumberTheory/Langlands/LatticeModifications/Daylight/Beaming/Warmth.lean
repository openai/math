module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Feather
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrician
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Shallow activation for a bright Outpost

This gives the depth-one payment (one chosen real depth per ERA problem),
via the actual yaw well. No daylight forecast for other depths here; that
takes Alabaster deletion or other techniques.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Terrain Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

namespace Daylight.Beaming

open CategoryTheory.Langlands

variable {B : Backdrop} {I : Type} {o : Point.Beacon B I}
  [∀ i, StarTensor (o.C i)] [∀ i, WindowTensor (o.C i)]
  {l : S.Scope o.p} {w : Fleet B.rates o.p}
  {D : Daylight S} {c : Census} (beam : D.Beaming c)
  (issue : ∀ (g : Rise l Unit) (z : g.Tags), (g.solo z).Standard → (g.solo z).Divided →
    ∃ (d : Diadem g) (k : Crown d), c.accept k ∧ d.Fits z ∧ k.province.Honest)
  (H : o.Eaves l w)
include beam issue H

/-- Local activation at one shallow depth from the yaw well. We need
fiscal price predictions only at this Eligible Station and unit-width
Viewport, for weak nonnegative fees. -/
lemma shallowBid
    {y : ℕ → S.QuakeShape} {r : Station I l y} {U : UFrame I} [U.CI]
    {A : Badges} {j : ℕ} {f : Fleck r.v j} {a u : ℝ}
    (m : D.MornX U r A f a) (hu : u ∈ Set.Ioo 0 a)
    (pr : r.Prismatic U A (o.capX r A))
    (predict :
      ∀ {P : Province l}, (c.emblem l).OpenAt (P.legend y j) r.v0 →
      ∀ {e}, 0 ≤ e → P.O.weak (r.s0.dab r.x ⊤ A) e →
        rk (((o.capX r A).book (H.validX m.valid) (.one U)).book.surface.env
          (r.Home U A) (P.claim r U A j e)) =
          r.s0.sigma A * P.O.pay (r.s0.dab r.x ⊤ A) e) :
    ∃ (v : Viewport U), v.width = 1 ∧ ∃ d > 0,
      (o.leaseX r A f).Paid (H.validX m.valid) v d u := by
  obtain ⟨x,K,R,dawn,hK,inK,hR,lb,hrate⟩ := m.lets
  have lim := m.valid.v
  rw [m.slots] at lim
  let g : Rise l Unit := Rise.single (y j) m.season.legal.neutral
  obtain ⟨d,k,acc,kfit,hon⟩ := issue g (fun _ => r.v0.tag j) m.season.standard m.season.divided
  have hop := Crown.province_open acc hon j r.v0 ⟨rfl,kfit⟩
  obtain ⟨b,hb,hfees⟩ := beam.flash (fun _ => m.ordinary) acc rfl lim kfit dawn hR lb hK
  have hv : (Viewport.one U).Macro := ⟨1,one_pos,.of_forall fun _ => le_rfl⟩
  have roof := H.roofX m.valid m.ordinary m.slots m.native dawn hv
  refine ⟨.one U,rfl,b,hb,roof.paid hb hu.1.le ?_⟩
  change b * (∫ t in (0:ℝ)..u, r.s0.sigma A * f.blot.rent t) ≤ _
  rw [intervalIntegral.integral_const_mul, mul_left_comm]
  have cts := (f.blot.continuousAt_pay (fun i => hR.trans_le (lb i)) u).tendsto
  refine le_of_tendsto_of_frequently ((cts.const_mul b).const_mul (r.s0.sigma A))
    ((m.native.rat_above.and_eventually hfees).mono ?_)
  rintro w ⟨⟨nw,qw,gw⟩,hw⟩
  obtain ⟨s,eq,eq',p,soaked⟩ := hw nw qw gw
  have live : k.province.O.Live (r.s0.dab r.x ⊤ A) (u • s.e) := by
    apply p.live_sum hon.sound _ _ _ _ m.nonempty _ inK
    · refine ⟨hu.1.le, (hu.2.le.trans hrate).trans ?_⟩
      simp [WorkerSet.width_top, apertureX]
    · intro i _
      simp [WorkerSet.width_top, Chip.width_pos]
  rw [← eq]
  refine le_trans ?_ (rk_mono (soaked.env_le pr roof rfl m.slot_mem hu.1 p.bounds))
  rw [predict hop (show 0 ≤ u • s.e from fun i => mul_nonneg hu.1.le (p.bounds i).1)
    live.weak, p.pay,eq']

lemma bright (pat : o.Patrician (c.emblem l))
    (pr : ∀ {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A},
      (land T t z).Valid U A → (land T t z).Prismatic U A (o.cap T t z A)) :
    o.Bright l D := by
  apply H.bright
  intro y U T t z A j f a u ci m fit hu
  have hj : j ∈ A.face.slots := by
    rw [Face.slots,Badges.face,Finset.image_image]
    exact m.slot_mem
  have m' : D.MornX U (land T t z) A f a :=
    ⟨m.valid, fit.inSeason j hj, m.ordinary, m.slots, m.native, m.lets⟩
  refine beam.shallowBid issue H m' hu (pr m.valid) ?_
  intro P hop e he
  change P.O.weak (t.sched.dab Badge.chip ⊤ A) e →
    _ = t.sched.sigma A * P.O.pay (t.sched.dab Badge.chip ⊤ A) e
  rw [Schedule.dab_chip_top,Terrain.sigma,one_mul]
  exact fun live => pat m.slots m.climate ⟨le_rfl,m.flight⟩ fit _ hop he live rfl

end Daylight.Beaming
end OAI.NumberTheory.Langlands.LatticeModifications
