module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Floor

/-!
# Near bank insurance

An insurance recipe measured against the (shared) spans. It prescribes
slots and ensures total credit at those spans comfortably exceeds yaw.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


structure Skater.Pointed (s : Skater S f D m) (j : s.spokes.I) (p : S.clock.Panel)
    (r : ℝ) : Prop where
  coarse (z : s.proj.g.Part (some (s.right j))) : s.proj.hire.finer z = false
  variant (z : s.proj.g.Part (some (s.right j))) : s.proj.hire.variant z = none
  reads (z : s.proj.g.Part (some (s.right j))) : s.proj.R.summand z.val.1 = S.clock.reads p
  recut (z : s.proj.g.Part (some (s.right j))) : (s.proj.hire.recut z).val ∈ Set.Icc 0 r

def Skater.Insured (s : Skater S f D m) (span : S.clock.Panel → ℝ) (yaw θ r ν : ℝ) : Prop :=
  ∀ g ∈ s.diag, ∃ p : s.spokes.I → S.clock.Panel,
    (∀ j, s.Pointed j (p j) r ∧ ν ≤ s.spokes.loss j) ∧
    yaw + ν ≤ ∑ j, θ^3 * (span (p j) * s.spokes.loss j)

namespace Antenna

open Real
variable [GenericKit.{0}] (a : Antenna S B b f t)

abbrev finalColor := a.s.t.colors b


lemma final_lim : Tendsto a.color a.s.U.f (𝓝 a.finalColor) :=
  a.s.climate.colors b a.hub

lemma speed_pos (p) : 0 < S.clock.speed a.finalColor p := inv_pos.mpr (exp_pos _)

lemma w_pos (p) : 0 < a.s.blot.w p := a.s.native.pos p

lemma span_pos (p) : 0 < a.span p := div_pos (a.w_pos p) (a.speed_pos p)

lemma span_speed (p) : a.span p * S.clock.speed a.finalColor p = a.s.blot.w p :=
  div_mul_cancel₀ _ (a.speed_pos p).ne'

lemma span_leg (i) : a.span (.inl i) = 1 := by
  rw [span,a.leg]
  exact div_self (a.w_pos _).ne'

lemma span_eq {p q} (e : S.clock.reads p = S.clock.reads q) :
    a.span p = a.span q := by
  rcases p with p|p <;> rcases q with q|q
  · rw [span_leg,span_leg]
  · cases e
  · cases e
  · rw [Option.some.inj e]

def PaidThrough (θ r : ℝ) (i : a.I) : Prop :=
  ∀ p, θ * a.span p * exp r * S.clock.speed (S.dial (a.color i) none).color p ≤ a.s.blot.w p

lemma paidThrough {θ r} (h : θ * exp r < 1) :
    ∀ᶠ i in a.s.U.f, a.PaidThrough θ r i := by
  apply eventually_all.mpr
  intro p
  have hh : θ * a.span p * exp r * S.clock.speed a.finalColor p < a.s.blot.w p := by
    calc
      _ = θ * exp r * (a.span p * S.clock.speed a.finalColor p) := by ring
      _ < _ := by rw [span_speed]; exact mul_lt_of_lt_one_left (a.w_pos p) h
  have lim : Tendsto (fun i => S.clock.speed (a.color i) p) a.s.U.f
      (𝓝 (S.clock.speed a.finalColor p)) :=
    (((tendsto_pi_nhds.mp a.final_lim) (S.clock.onset p)).rexp).inv₀ (exp_pos _).ne'
  exact (lim.const_mul _).eventually (ge_mem_nhds hh)

open FieldSetup FieldSetup.Scope.Quake

def PerBeam (S : FieldSetup F) : Prop :=
  ∀ {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool} {x y : q.Site s}
    {depth : (q.shape.profile s).BoxIdx → ℝ} (b : S.clock.Summand),
    Tags.String.Box (Fr.ideal p) depth x.string y.string →
    0 < depth (.inl 0) →
    ∀ {g}, x.label = (y.offset g).label →
    ∀ {d : S.Dial}, d.Sorted p q.shape s → ∀ {t j : ℝ}, 0 < t →
    (∀ i, S.clock.reads ((q.shape.arr s).panelEquiv i) = b →
      t * exp j * S.clock.speed d.color ((q.shape.arr s).panelEquiv i) ≤
      depth ((q.shape.profile s).outIdx i)) →
    (x.path d b j).See (y.path d b j) (S.move b g) t

section
variable (law : PerBeam S) {i : a.I} (h : a.s.Wears D) (P : Projector S D (a.s.m D i))
include law

lemma see_beam [HaveKinematics] {c : a.Center i} {d x g} (hx : a.Admitted h c d x g)
    (φ : Offset S.n F) (j : P.R.Slot)
    (ho : Ordered a.o.p a.s.shape false (a.tone P j))
    {u} (hu : 0 < u)
    (hv : ∀ z, S.clock.reads z = P.R.summand j.1 →
      u * Real.exp (P.hire.recut j) * S.clock.speed (a.dial P j).color z ≤
      a.s.blot.w z * d) :
    (a.film P x j).See (a.film P (a.lamp c h φ) j)
      (S.move (P.R.summand j.1) ((a.drift i * φ)⁻¹ * (g * x.offset (P.badge j)))) u := by
  rw [a.lamp_path h,a.film_path h]
  let A := a.s.shape.arr false
  have speed := A.boxSpeed_fast a.o.p.2.pos a.s.native
  let dep := fun z => A.boxSpeed a.o.p a.s.blot.w z * d
  refine law (q := a.s.q i) (depth := dep) _ ?_ (mul_pos (speed.pos _) hx.pos) ?_
    (a.l.kinematics.sorted (subset_closure ho) _) hu ?_
  · exact hx.contact
  · have hc : ((a.focus c).site false).label = a.s.blot.addr (a.drift i) := hx.on.2
    rw [a.addr_label ((a.read h x).site false) hx.label,
      a.addr_label _ (a.addr_label _ hc φ), mul_inv_cancel_left]
  · intro z hz
    change _ ≤ A.boxSpeed _ _ (A.profile.outIdx z) * _
    rw [A.boxSpeed_out]
    exact hv _ hz


end

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
