module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer.HighGear
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.License

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Hitch
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.Good.Lane
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Hail
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Coal
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Ignites.Velour

/-!
# Broadcast at limiting speeds

At rational velocities the station beacon is given by the kitchen itself.
Through the high-gear dealer one may ask at arbitrarily close velocities
from above. Apply the same station beacon at these rational velocities.
The particular pair being tested itself travels unchanged, and the
kernel cut of the upper velocity contains the one we are testing;
price varies continuously. This grants ignition at the limit by
patching annual tests. No assertion of an integral plot at arbitrary
real velocity is needed.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
open Lander Author Mandate Iris Cuisine Quest
open Supply Stamen _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    [Serre.Available.{0}] [PIT.ShadeTools] {d : Dealer S}

open Sponge _root_.Topology

omit [GenericKit] [Serre.Available] [PIT.ShadeTools] in
private lemma repricing {y} (q : Site l y) (g : q.Good)
    {t gross m n : ℝ} (h : t * gross = S.clock.kappa 0 q.s.w * m * n)
    (L : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ w in 𝓝 q.s.w, ∃ t', t' * gross = S.clock.kappa 0 w * m * n ∧
      |(t * L)⁻¹ - (t' * L)⁻¹| ≤ ε := by
  let k := S.clock.kappa 0
  have nz : k q.s.w ≠ 0 := (S.clock.kappa_pos _ g.sane.native.pos).ne'
  have cont : ContinuousAt k q.s.w := by
    apply ContinuousAt.div_const
    apply tendsto_finsetProd
    exact fun i _ =>
      ((continuous_apply _).continuousAt.inv₀ (g.sane.native.pos i).ne').pow _ |>.tendsto
  have ratio : Tendsto (fun w => k w / k q.s.w) (𝓝 q.s.w) (𝓝 1) :=
    div_self nz ▸ cont.tendsto.div_const _
  have lim : Tendsto (fun w => (k w / k q.s.w)⁻¹ * (t * L)⁻¹) (𝓝 q.s.w) (𝓝 ((t * L)⁻¹)) := by
    simpa using (ratio.inv₀ one_ne_zero).mul_const ((t * L)⁻¹)
  filter_upwards [lim.eventually (Metric.ball_mem_nhds _ he)] with w hw
  refine ⟨k w / k q.s.w * t, ?_, ?_⟩
  · rw [mul_assoc,h,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ nz]
  · rw [mul_assoc,mul_inv _ (_ * _),abs_sub_comm,← Real.dist_eq]
    exact (Metric.mem_ball.mp hw).le

omit [GenericKit] [Serre.Available] [PIT.ShadeTools] in
private lemma upper {y} (q : Site l y) :
    ∃ᶠ w in 𝓝 q.s.w, q.s.w ≤ w ∧ (q.drive w).s.Rational := by
  obtain ⟨_,t,h,r⟩ := rat_descenders q.s.w
  intro no
  obtain ⟨n,hn⟩ := (t.eventually no).exists
  exact hn ⟨fun i => (h n i).le, r n⟩

public theorem broadcast_drive [License] {H} (h : x.Riancy H d) : x.Broadcast H d.highGear := by
  intro I U b y a f ci play j hj Ω pos _ _ _ _ s c
  by_cases rat : a.site.s.Rational
  · exact (h a f ci play rat).beacon j Ω hj pos
      { s with wins := s.wins _ le_rfl }
  let := ci
  let q := a.site
  have g : q.Good := play.good
  have near : ∀ᶠ w in 𝓝 q.s.w, (q.drive w).s.Rational → (a.drive w).Kitchen d :=
    g.drive_rat.mono fun _ good r => h _ f ci (play.drive (good r)) r
  have cab : GoodCab a.cab a.curtain :=
    ⟨g, near.mono fun _ k r => (k r).rich⟩
  have often : ∃ᶠ w in 𝓝 q.s.w, q.s.w ≤ w ∧ (a.drive w).Kitchen d :=
    ((upper q).and_eventually near).mono fun _ i => ⟨i.1.1, i.2 i.1.2⟩

  intro hi hc δ hd nr x y hx hy snow t price α β X Y m hb mark l r
  -- Any kitchen suffices to check joint eligibility as a swell.
  obtain ⟨_,_,k⟩ := often.exists
  obtain ⟨_,L⟩ := l.swell
  obtain ⟨_,R⟩ := r.swell
  have z := k.kiln.join mark L R

  refine Ignites.velour (.of_forall fun i => (k.kiln.left.furnished i).toGood.bright)
    (k.kiln.fits z) ?_
  intro ε he
  let lenY := len _ (meal U a.cab.bare.lamp Y)
  obtain ⟨w,⟨up,warm⟩,u,n,t',pay,approx⟩ := (often.and_eventually (cab.drive.and
    ((snow.nearby g).and (repricing q g price lenY he)))).exists
  have incl := License.mono cab (u warm.playing.good) up snow n z c
  exact ⟨_,_,approx,incl,
    warm.beacon j Ω hj pos ⟨s.left,s.right,s.here,s.there,s.good,s.wins w up⟩
      hi hc δ hd nr x y hx hy n t' pay m hb mark l r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
