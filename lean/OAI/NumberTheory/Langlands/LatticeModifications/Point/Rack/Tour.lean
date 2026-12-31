module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack

/-!
# Touring with the masks

One arithmetic candidate, deep strong in all players with the safety
features. In any lead player we also enjoy rank and capture given full
pressure and coupon revenue.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack

open CategoryTheory.Langlands

open _root_.Filter Supply Rates

variable {I F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}]
  {z : I → Badge → ℕ} {A : Badges} {f : Face} {t : Tuner}
  (r : Rack z A) (g : r.Tour S f)
  {p : Notary.Claim S T} (U : UFrame I)
  (H : Booth p f)

def Shows (a : r.Conductor p) (t : Tuner) :=
  ∀ᶠ j in (p.run.during U).f, ∃ c, H j c ∧ (g j.1).Shows t c (a j)

/-- Revenue required, in scanner units, through every ordinary width.
A bit less than total harvest minus jet rent is enough. -/
def Gross (t : Tuner) (η : ℝ) :=
  ∀ a, r.Shows g U H a t →
    ∀ x, p.run.Hits U p.limit z A x →
    ∀ b > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j in (p.run.during U).f, ∀ d ≥ b,
      d * ((p.limit.sched.harvest A - ((p.lease z A).r p.u + η) - ε) *
        (full z A p).unit j) ≤ rk ((r.reveal a j).push d (genRed d (x j)))

variable {r g U H}

lemma Plays.lean {a} (h : r.Plays g U H a t) {η} (earn : r.Gross g U H t η)
    {x} (win : p.run.Prize U p.limit z A x) :
    (p.lease z A).job.LeanScreen (p.run.during U) p.u
      (fun j => (r.reveal a j).sieve (x j)) η := by
  intro b hb ε he
  have showy : r.Shows g U H a t :=
    h.mono fun _ => Exists.imp fun _ v => ⟨v.1,v.2.2⟩
  filter_upwards [win.fits _ (half_pos he),
    earn a showy x win.hits b hb _ (half_pos he)] with j hi lo d hd
  have v := (hb.trans_le hd).le
  change rk (((r.reveal a j).sieve (x j)).screen d) ≤ _
  rw [Camera.receipt,PointJob.weight _ v]
  change rk (x j) ≤ (_ + _) * (full z A p).unit j at hi
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hi v) (lo d hd)).trans_eq ?_
  change _ = d * (((p.lease z A).r p.u + η + ε) * (full z A p).unit j)
  ring

variable (r g U H) (φ : ∀ i, Broadcast S B (T i) f t) (z₀ : ℝ)

structure Service : Prop where
  live : p.run.Live U p.limit z A
  pos : 0 < p.u
  valid : (r.rest p).Valid (p.run.during U)
  tier : Tiered z A p U
  screen : H.Screen φ U z₀
  fits : r.Fits g U B t z₀
  thin : r.Thin g U
  guards : r.Guards g U t H

variable {r g U H φ z₀}
  (h : r.Service g U H φ z₀)

include h

lemma Service.strong {x} (hx : p.run.Earns U p.limit z A x) :
    (p.session z A).strong U (x ⊓ r.send g φ) := by
  obtain ⟨a,ha,ta⟩ := plays h.screen h.fits
  have takes := h.live.works.inf (h.live.works.takes x) ta
  exact ((h.live.session p.fleck h.pos).strong_iff takes).mpr
    ((ha.safe h.thin h.guards h.valid h.pos h.tier hx).strong
      (Lease.positive ..) h.pos)

lemma Service.lead {η} (earn : r.Gross g U H t η)
    (full : (p.lease z A).job.Full (p.run.during U) p.u)
    {x} (hx : p.run.Wins U p.limit z A x) :
    (p.session z A).small U (x ⊓ r.send g φ) η ∧
      (p.lease z A).job.Captures (p.run.during U) p.u
        (p.run.lifted (x ⊓ r.send g φ)) η := by
  obtain ⟨a,ha,ta⟩ := plays h.screen h.fits
  have takes := h.live.works.inf (h.live.works.takes x) ta
  have sc := ha.lean earn hx
  refine ⟨((h.live.session p.fleck h.pos).small_iff takes).mpr sc.small, ?_⟩
  have cap := (ha.safe h.thin h.guards h.valid h.pos h.tier hx.hits).captures sc
    (Lease.positive ..) h.pos full
  rw [← add_zero η]
  refine cap.transfer ?_ h.pos
  intro ε he
  rw [zero_add]
  exact (h.live.gap takes (h.live.works.takes _) (Eventually.of_forall fun _ => le_rfl)
    ε he).mono (fun _ k => k.2)
